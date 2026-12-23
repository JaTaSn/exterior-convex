# ffk51_onestep_check.py -- numerical attack on the one-step coloured Lovász bound
# (Frankl-Füredi-Kalai 1988, Theorem 5.1, the case r > k):
#
#     |Δℱ|^k · C(r,k)^(k-1)  ≥  C(r,k-1)^k · |ℱ|^(k-1)     for every finite ℱ ⊂ ℳ(k, r).
#
# ℳ(k, r) = rainbow k-subsets of ℕ, colour of n = residue of n mod r (values 1..r).
#
# Changelog (reverse chronological):
# 2026-12-22 - Claude Opus 5.6 (jts-pc): the C helper is built in the system's temporary directory (or in
#   FFK51_BINDIR), no longer at a fixed path of one session, so that the script runs elsewhere.
# 2026-12-06 - Claude Opus 5.5 (jts-pc): later the same day: modes `blocks` and `swap` added;
#   `exhaustive --split p` (2^p parallel chunks per ground, via env SPLIT_P/SPLIT_C to the C
#   helper); the helper is now rebuilt atomically (two runs rebuilding it at once crashed one).
#   Results: runs/2026-12-06_ffk51-onestep-check.md.
# 2026-12-06 - Claude Opus 5.5 (jts-pc): created.  Modes:
#   colex      exact check of the inequality on every colex initial segment ℐ(m, k, r), m ≤ M,
#              shadow maintained incrementally as a hash set of bitmasks; independent
#              cross-check of |Δℐ(m)| against a recursive (cascade) formula on sampled m.
#   blocks     the cascade formula alone, at structured m far beyond the direct range (block
#              ends and starts, random positions, inner block ends).
#   exhaustive exact minimum shadow for every family size inside a ground set with chosen
#              colour-class sizes (Gray-code enumeration of all candidate shadows, in C,
#              compiled on the fly), then the inequality on those minima and a comparison with
#              |Δℐ(m)| (the coloured Kruskal-Katona theorem predicts ≥, with = when ℐ(m) fits).
#   anneal     simulated annealing over candidate shadows S in grounds with chosen (also very
#              unbalanced) class sizes; family = all rainbow k-sets with every face in S.
#   swap       fixed-size local search over families (swap one member for a non-member).
#   table      dumps the JSON-lines output of the other modes.
#   All decisions are made in Python integers; floats only for reporting.
#
# Usage examples:
#   python3 ffk51_onestep_check.py colex --k 3 --rmin 4 --rmax 16 --M 1000000 --out A.jsonl
#   python3 ffk51_onestep_check.py exhaustive --k 3 --r 4 --Emax 30 --out B.jsonl
#   python3 ffk51_onestep_check.py anneal --k 3 --r 4 --sizes 6,6,6,6 --runs 8 --out C.jsonl
import argparse, json, math, os, random, subprocess, sys, tempfile, time, itertools
from array import array
from math import comb, log, exp
from multiprocessing import Pool

# ----------------------------------------------------------------------------------------
# elementary symmetric functions and the colex counting / cascade formula


def ek(sizes, k):
    """e_k of a list of non-negative integers."""
    dp = [1] + [0] * k
    for s in sizes:
        if s:
            for j in range(k, 0, -1):
                dp[j] += dp[j - 1] * s
    return dp[k]


def cls(N, c, r):
    """number of t in [1..N] with t ≡ c (mod r), c in 0..r-1."""
    if c == 0:
        return N // r
    return 0 if N < c else (N - c) // r + 1


def cnt(k, A, N, r):
    """number of rainbow k-subsets of [N] all of whose colours lie in A."""
    return ek([cls(N, c, r) for c in A], k)


def dform(k, A, m, r):
    """|Δ| of the first m members, in colex order, of the rainbow k-subsets of ℕ with colours in
    A (cascade recursion; independent of the hash-set computation)."""
    if m == 0:
        return 0
    if k == 1:
        return 1  # the empty set
    hi = 1
    while cnt(k, A, hi, r) < m:
        hi *= 2
    lo = hi // 2  # cnt(lo) < m (or lo = 0)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if cnt(k, A, mid, r) >= m:
            hi = mid
        else:
            lo = mid
    n = hi
    base = cnt(k, A, n - 1, r)
    j = m - base
    c = n % r
    A2 = tuple(x for x in A if x != c)
    if base > 0:
        return cnt(k - 1, A, n - 1, r) + dform(k - 1, A2, j, r)
    return j + dform(k - 1, A2, j, r)


# ----------------------------------------------------------------------------------------
# mode A: colex initial segments, hash-set shadow


def rgen(j, N, forb, r):
    """rainbow j-subsets of [N] with no colour in the bitmask forb, colex order; yields
    (bitmask, tuple of single-bit masks)."""
    if j == 0:
        yield 0, ()
        return
    for n in range(j, N + 1):
        c = n % r
        if (forb >> c) & 1:
            continue
        nb = 1 << n
        for m, bits in rgen(j - 1, n - 1, forb | (1 << c), r):
            yield m | nb, bits + (nb,)


def colex_case(args):
    k, r, M, keepD = args
    t0 = time.time()
    Ck, Ckm1 = comb(r, k), comb(r, k - 1)
    A = Ckm1 ** k          # T(m) = A m^(k-1)
    U = Ck ** (k - 1)      # need D^k U ≥ T(m)
    lc, lck, ex = log(Ckm1), log(Ck), (k - 1) / k
    shadow = set()
    D = 0
    m = 0
    d = 1
    dkU = U
    Darr = array('i', [0])
    viol = []
    eqs = []
    rho_min_noneq = (float('inf'), None)
    intervals = []  # per interval between equality points
    cur = dict(start=0, rmin=float('inf'), at=None, smin=None, s0=0, s0_first=None)
    n = 0
    done = False
    while not done:
        n += 1
        c = n % r
        nb = 1 << n
        for Rm, bits in rgen(k - 1, n - 1, 1 << c, r):
            m += 1
            if Rm not in shadow:
                shadow.add(Rm)
                D += 1
            fm = Rm | nb
            for b in bits:
                f = fm ^ b
                if f not in shadow:
                    shadow.add(f)
                    D += 1
            if keepD:
                Darr.append(D)
            T = A * m ** (k - 1)
            while dkU < T:
                d += 1
                dkU = d ** k * U
            if D < d:
                viol.append((m, D, d))
            if D == d and dkU == T:
                eqs.append(m)
                cur['end'] = m
                intervals.append(cur)
                cur = dict(start=m, rmin=float('inf'), at=None, smin=None, s0=0, s0_first=None)
            else:
                lr = log(D) - lc - ex * (log(m) - lck)
                rho = exp(lr)
                if rho < rho_min_noneq[0]:
                    rho_min_noneq = (rho, m)
                if rho < cur['rmin']:
                    cur['rmin'], cur['at'] = rho, m
                s = D - d
                if cur['smin'] is None or s < cur['smin']:
                    cur['smin'] = s
                if s == 0:
                    cur['s0'] += 1
                    if cur['s0_first'] is None:
                        cur['s0_first'] = m
            if m >= M:
                done = True
                break
    cur['end'] = None
    intervals.append(cur)
    expected = [Ck * x ** k for x in range(1, M + 1) if Ck * x ** k <= M]
    # independent cross-check of |Δℐ(m)| by the cascade formula
    xchk = None
    if keepD:
        rng = random.Random(1000 * k + r)
        sample = set(range(1, min(M, 3000) + 1))
        sample |= {rng.randint(1, M) for _ in range(3000)}
        for e in eqs:
            sample |= {e - 1, e, e + 1}
        sample = sorted(x for x in sample if 1 <= x <= M)
        Afull = tuple(range(r))
        bad = [x for x in sample if dform(k, Afull, x, r) != Darr[x]]
        xchk = dict(n=len(sample), bad=bad[:10])
        # recheck violations independently, if any
        for (mm, DD, dd) in viol[:20]:
            DD2 = dform(k, Afull, mm, r)
            viol_recheck = DD2 ** k * U < A * mm ** (k - 1)
            xchk.setdefault('viol_recheck', []).append((mm, DD, DD2, viol_recheck))
    return dict(mode='colex', k=k, r=r, M=M, nmax=n, D_at_M=D, nviol=len(viol), viol=viol[:20],
                eqs=eqs, eqs_expected=(eqs == expected), rho_min_noneq=rho_min_noneq,
                intervals=intervals, xchk=xchk, secs=round(time.time() - t0, 1))


# ----------------------------------------------------------------------------------------
# mode B: exhaustive minimum shadow inside a ground set with given class sizes (C helper)

CSRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
/* argv: k r a_1..a_r ; enumerates all subsets S of the rainbow (k-1)-sets (Gray code) and
   records, for each g = number of rainbow k-sets with all faces in S, the least |S|. */
static int popc(uint32_t x){return __builtin_popcount(x);}
int main(int argc,char**argv){
  int k=atoi(argv[1]), r=atoi(argv[2]); int col[32]; int nv=0;
  for(int i=0;i<r;i++){int a=atoi(argv[3+i]); for(int t=0;t<a;t++) col[nv++]=i;}
  uint32_t *faces=malloc(sizeof(uint32_t)*(1u<<20)); int E=0;
  uint32_t *cells=malloc(sizeof(uint32_t)*(1u<<20)); int T=0;
  for(uint32_t s=0;s<(1u<<nv);s++){int p=popc(s); if(p!=k-1&&p!=k) continue;
    uint32_t cm=0; int ok=1; for(int v=0;v<nv;v++) if(s>>v&1){ if(cm>>col[v]&1){ok=0;break;} cm|=1u<<col[v]; }
    if(!ok) continue; if(p==k-1) faces[E++]=s; else cells[T++]=s; }
  if(E>40){fprintf(stderr,"E=%d too big\n",E); return 1;}
  /* face lookup: faces are generated in increasing order -> binary search */
  int *deg=calloc(E,sizeof(int)); int *cf=malloc(sizeof(int)*T*k);
  for(int c=0;c<T;c++){int q=0; for(int v=0;v<nv;v++) if(cells[c]>>v&1){ uint32_t f=cells[c]^(1u<<v);
      int lo=0,hi=E-1; while(lo<hi){int mid=(lo+hi)/2; if(faces[mid]<f) lo=mid+1; else hi=mid;}
      cf[c*k+q++]=lo; deg[lo]++; } }
  int *off=malloc(sizeof(int)*(E+1)); off[0]=0; for(int f=0;f<E;f++) off[f+1]=off[f]+deg[f];
  int *up=malloc(sizeof(int)*off[E]); int *fill=calloc(E,sizeof(int));
  for(int c=0;c<T;c++) for(int q=0;q<k;q++){int f=cf[c*k+q]; up[off[f]+fill[f]++]=c;}
  unsigned char *miss=malloc(T); for(int c=0;c<T;c++) miss[c]=k;
  int *best=malloc(sizeof(int)*(T+1)); uint64_t *bm=calloc(T+1,sizeof(uint64_t));
  for(int g=0;g<=T;g++) best[g]=1<<30; best[0]=0;
  /* optional split: env SPLIT_P=p, SPLIT_C=chunk -> the top p faces are fixed to the bits of
     chunk and only the low E-p faces are Gray-enumerated (chunks together cover all of 2^E) */
  int P=getenv("SPLIT_P")?atoi(getenv("SPLIT_P")):0; uint64_t CH=getenv("SPLIT_C")?strtoull(getenv("SPLIT_C"),0,10):0;
  int sz=0; int g=0; uint64_t hib=0;
  for(int q=0;q<P;q++) if(CH>>q&1){ int b=E-P+q; hib|=1ULL<<b; sz++; for(int t=off[b];t<off[b+1];t++){ if(--miss[up[t]]==0) g++; } }
  if(sz<best[g]){best[g]=sz; bm[g]=hib;}
  uint64_t N=1ULL<<(E-P);
  for(uint64_t i=1;i<N;i++){ int b=__builtin_ctzll(i); uint64_t gray=(i^(i>>1))|hib;
    if(gray>>b&1){ sz++; for(int t=off[b];t<off[b+1];t++){ if(--miss[up[t]]==0) g++; } }
    else { sz--; for(int t=off[b];t<off[b+1];t++){ if(miss[up[t]]++==0) g--; } }
    if(sz<best[g]){best[g]=sz; bm[g]=gray;} }
  printf("E %d T %d nv %d\n",E,T,nv);
  for(int f=0;f<E;f++) printf("F %u\n",faces[f]);
  for(int g=0;g<=T;g++) printf("B %d %d %llu\n",g,best[g],(unsigned long long)bm[g]);
  return 0; }
"""

# where the C helper is built; override with FFK51_BINDIR
BINDIR = os.environ.get('FFK51_BINDIR') or os.path.join(tempfile.gettempdir(), f'ffk51-{os.getuid()}')


def build_c():
    os.makedirs(BINDIR, exist_ok=True)
    src = os.path.join(BINDIR, 'minshadow.c')
    exe = os.path.join(BINDIR, 'minshadow')
    if os.path.exists(exe) and os.path.exists(src) and open(src).read() == CSRC:
        return exe  # already built from this very source (several runs may share it)
    tmp = f'{exe}.{os.getpid()}'
    tsrc = os.path.join(BINDIR, f'minshadow_{os.getpid()}.c')
    with open(tsrc, 'w') as fh:
        fh.write(CSRC)
    subprocess.run(['gcc', '-O3', '-march=native', '-o', tmp, tsrc], check=True)
    os.replace(tsrc, src)
    os.replace(tmp, exe)  # atomic: running copies keep their inode
    return exe


def holds(k, r, D, m):
    return D ** k * comb(r, k) ** (k - 1) >= comb(r, k - 1) ** k * m ** (k - 1)


def rho(k, r, D, m):
    return D / (comb(r, k - 1) * (m / comb(r, k)) ** ((k - 1) / k))


def run_c(args):
    exe, k, r, a, P, ch = args
    env = dict(os.environ, SPLIT_P=str(P), SPLIT_C=str(ch))
    out = subprocess.run([exe, str(k), str(r)] + [str(x) for x in a], capture_output=True,
                         text=True, check=True, env=env).stdout.split('\n')
    E = T = None
    faces, best = [], {}
    for line in out:
        p = line.split()
        if not p:
            continue
        if p[0] == 'E':
            E, T = int(p[1]), int(p[3])
        elif p[0] == 'F':
            faces.append(int(p[1]))
        elif p[0] == 'B':
            best[int(p[1])] = (int(p[2]), int(p[3]))
    return E, T, faces, best


def exhaustive_case(args, pre=None):
    exe, k, r, a = args
    t0 = time.time()
    E, T, faces, best = pre if pre is not None else run_c((exe, k, r, a, 0, 0))
    # suffix minimum: min shadow for size m = min{|S| : g(S) ≥ m}
    minsh = [None] * (T + 2)
    wit = [None] * (T + 2)
    cur, cw = 1 << 30, None
    for g in range(T, -1, -1):
        if best[g][0] < cur:
            cur, cw = best[g][0], best[g][1]
        minsh[g], wit[g] = cur, cw
    Afull = tuple(range(r))
    viol, below_colex, eq_colex, eqs = [], [], 0, []
    rmin = (float('inf'), None)
    for m in range(1, T + 1):
        D = minsh[m]
        if not holds(k, r, D, m):
            # independent re-verification: rebuild the family from the witness shadow
            viol.append((m, D, verify_witness(k, r, a, faces, wit[m], m)))
        if D ** k * comb(r, k) ** (k - 1) == comb(r, k - 1) ** k * m ** (k - 1):
            eqs.append(m)
        else:
            rr = rho(k, r, D, m)
            if rr < rmin[0]:
                rmin = (rr, m)
        Dc = dform(k, Afull, m, r)
        if D < Dc:
            below_colex.append((m, D, Dc))
        elif D == Dc:
            eq_colex += 1
    return dict(mode='exhaustive', k=k, r=r, a=list(a), E=E, T=T, nviol=len(viol), viol=viol[:10],
                below_colex=below_colex[:10], n_below_colex=len(below_colex), eq_colex=eq_colex,
                eqs=eqs, rho_min_noneq=rmin, secs=round(time.time() - t0, 1))


def verify_witness(k, r, a, faces, mask, m):
    """rebuild the closure family of the witness shadow in pure Python; return (|ℱ|, |Δℱ|, holds)."""
    col = [i for i in range(r) for _ in range(a[i])]
    S = {faces[i] for i in range(len(faces)) if (mask >> i) & 1}
    nv = len(col)
    fam = []
    for cset in itertools.combinations(range(nv), k):
        if len({col[v] for v in cset}) < k:
            continue
        cm = sum(1 << v for v in cset)
        if all((cm ^ (1 << v)) in S for v in cset):
            fam.append(cm)
    fam = fam[:m]
    sh = {cm ^ (1 << v) for cm in fam for v in range(nv) if (cm >> v) & 1}
    return (len(fam), len(sh), holds(k, r, len(sh), len(fam)))


def class_vectors(k, r, Emax):
    """non-increasing class-size vectors with ≥ k positive entries and e_{k-1} ≤ Emax and
    total ≤ 31 vertices; returns the maximal ones (componentwise) plus residue grounds [n]."""
    vecs = []

    def rec(prefix, maxv):
        if len(prefix) == r:
            if sum(1 for x in prefix if x) >= k and sum(prefix) <= 31 and ek(prefix, k - 1) <= Emax:
                vecs.append(tuple(prefix))
            return
        for v in range(maxv, -1, -1):
            p = prefix + [v]
            if ek(p, k - 1) <= Emax:
                rec(p, v)
    rec([], 40)
    vs = set(vecs)
    maximal = []
    for v in vecs:
        dom = False
        for i in range(r):
            w = list(v)
            w[i] += 1
            w = tuple(sorted(w, reverse=True))
            if w in vs:
                dom = True
                break
        if not dom:
            maximal.append(v)
    return sorted(maximal, key=lambda v: ek(v, k - 1))


# ----------------------------------------------------------------------------------------
# mode C: simulated annealing over candidate shadows


class Ground:
    def __init__(self, k, r, a):
        self.k, self.r, self.a = k, r, list(a)
        col = [i for i in range(r) for _ in range(a[i])]
        self.col = col
        nv = len(col)
        self.nv = nv
        faces, fidx = [], {}
        for fs in itertools.combinations(range(nv), k - 1):
            if len({col[v] for v in fs}) == k - 1:
                fidx[fs] = len(faces)
                faces.append(fs)
        cells, cf = [], []
        for cs in itertools.combinations(range(nv), k):
            if len({col[v] for v in cs}) == k:
                cells.append(cs)
                cf.append([fidx[cs[:i] + cs[i + 1:]] for i in range(k)])
        self.faces, self.fidx, self.cells, self.cf = faces, fidx, cells, cf
        up = [[] for _ in faces]
        for c, fl in enumerate(cf):
            for f in fl:
                up[f].append(c)
        self.up = up


def anneal_run(args):
    k, r, a, steps, seed, start, grange = args
    G = Ground(k, r, a)
    rng = random.Random(seed)
    E, T = len(G.faces), len(G.cells)
    inS = [False] * E
    Slist, pos = [], [-1] * E
    miss = [k] * T
    st = dict(g=0)
    const = (k - 1) * log(comb(r, k)) - k * log(comb(r, k - 1))

    def toggle(f):
        if inS[f]:
            inS[f] = False
            i = pos[f]
            last = Slist[-1]
            Slist[i] = last
            pos[last] = i
            Slist.pop()
            pos[f] = -1
            for c in G.up[f]:
                if miss[c] == 0:
                    st['g'] -= 1
                miss[c] += 1
        else:
            inS[f] = True
            pos[f] = len(Slist)
            Slist.append(f)
            for c in G.up[f]:
                miss[c] -= 1
                if miss[c] == 0:
                    st['g'] += 1

    def energy():
        g = st['g']
        if g == 0 or not Slist:
            return float('inf')
        pen = 0.0
        if grange is not None:
            lo, hi = grange
            if g < lo:
                pen = 5.0 * (lo - g) / lo
            elif g > hi:
                pen = 5.0 * (g - hi) / hi
        return k * log(len(Slist)) - (k - 1) * log(g) + const + pen

    # starting point
    nv = G.nv
    if start == 'random':
        p = rng.uniform(0.2, 0.9)
        for f in range(E):
            if rng.random() < p:
                toggle(f)
    elif start == 'submultipartite':
        keep = set()
        for i in range(r):
            vs = [v for v in range(nv) if G.col[v] == i]
            keep |= set(rng.sample(vs, rng.randint(0, len(vs))))
        for f, fs in enumerate(G.faces):
            if all(v in keep for v in fs):
                toggle(f)
    elif start == 'star':
        v0 = rng.randrange(nv)
        for f, fs in enumerate(G.faces):
            if v0 in fs or rng.random() < 0.1:
                toggle(f)
    elif start == 'fewcolours':
        cols = set(rng.sample(range(r), min(r, k + rng.randint(0, 1))))
        for f, fs in enumerate(G.faces):
            if all(G.col[v] in cols for v in fs):
                toggle(f)
    if not Slist:
        toggle(rng.randrange(E))
    e = energy()
    best = (e, list(Slist))
    T0, T1 = 0.08, 0.0005
    for it in range(steps):
        temp = T0 * (T1 / T0) ** (it / steps)
        u = rng.random()
        if u < 0.45 and Slist:
            f = rng.choice(Slist)
        elif u < 0.9 and Slist:
            f0 = rng.choice(Slist)
            cl = G.up[f0]
            if not cl:
                continue
            c = rng.choice(cl)
            mf = [f for f in G.cf[c] if not inS[f]]
            if not mf:
                continue
            f = rng.choice(mf)
        else:
            f = rng.randrange(E)
        toggle(f)
        e2 = energy()
        if e2 <= e or rng.random() < exp(-(e2 - e) / temp):
            e = e2
            if e < best[0] - 1e-12:
                best = (e, list(Slist))
        else:
            toggle(f)
    # exact evaluation of the best state: closure family and its true shadow
    S = set(best[1])
    fam = [c for c in range(T) if all(f in S for f in G.cf[c])]
    sh = {f for c in fam for f in G.cf[c]}
    m, D = len(fam), len(sh)
    res = dict(mode='anneal', k=k, r=r, a=list(a), seed=seed, start=start, grange=grange,
               m=m, D=D)
    if m:
        res['holds'] = holds(k, r, D, m)
        res['equality'] = D ** k * comb(r, k) ** (k - 1) == comb(r, k - 1) ** k * m ** (k - 1)
        res['rho'] = rho(k, r, D, m)
        res['D_colex'] = dform(k, tuple(range(r)), m, r)
        # used vertices per class
        used = sorted({v for c in fam for v in G.cells[c]})
        res['used_per_class'] = [sum(1 for v in used if G.col[v] == i) for i in range(r)]
    return res


def swap_run(args):
    """fixed-size local search over families: |ℱ| = m is kept exactly, a move swaps one member
    for a non-member, objective |Δℱ| (Metropolis).  Independent of Theorem 1.2."""
    k, r, a, m, steps, seed = args
    G = Ground(k, r, a)
    rng = random.Random(seed)
    T = len(G.cells)
    if m > T:
        return None
    inF = [False] * T
    if seed % 2:
        fam = rng.sample(range(T), m)
    else:
        # compact start: first m cells in colex order for a random vertex ordering
        perm = list(range(G.nv))
        rng.shuffle(perm)
        fam = sorted(range(T), key=lambda c: sorted((perm[v] for v in G.cells[c]), reverse=True))[:m]
    pos = [-1] * T
    for i, c in enumerate(fam):
        inF[c], pos[c] = True, i
    cnt = [0] * len(G.faces)
    for c in fam:
        for f in G.cf[c]:
            cnt[f] += 1
    D = sum(1 for x in cnt if x)
    best = (D, list(fam))
    T0, T1 = 1.0, 0.05
    for it in range(steps):
        temp = T0 * (T1 / T0) ** (it / steps)
        cout = fam[rng.randrange(m)]
        # candidate to add: a non-member sharing a face with the current shadow, or random
        for _ in range(50):
            if rng.random() < 0.9:
                c0 = fam[rng.randrange(m)]
                f = rng.choice(G.cf[c0])
                cin = rng.choice(G.up[f])
            else:
                cin = rng.randrange(T)
            if not inF[cin]:
                break
        if inF[cin]:
            continue
        delta = 0
        for f in G.cf[cout]:
            cnt[f] -= 1
            if cnt[f] == 0:
                delta -= 1
        for f in G.cf[cin]:
            if cnt[f] == 0:
                delta += 1
            cnt[f] += 1
        if delta <= 0 or rng.random() < exp(-delta / temp):
            i = pos[cout]
            fam[i] = cin
            pos[cin], pos[cout] = i, -1
            inF[cin], inF[cout] = True, False
            D += delta
            if D < best[0]:
                best = (D, list(fam))
        else:
            for f in G.cf[cin]:
                cnt[f] -= 1
            for f in G.cf[cout]:
                cnt[f] += 1
    # exact re-evaluation of the best family from scratch
    fam = best[1]
    sh = {f for c in fam for f in G.cf[c]}
    Dx = len(sh)
    return dict(mode='swap', k=k, r=r, a=list(a), m=len(set(fam)), seed=seed, D=Dx,
                D_track=best[0], holds=holds(k, r, Dx, len(set(fam))),
                D_colex=dform(k, tuple(range(r)), len(set(fam)), r), rho=rho(k, r, Dx, len(set(fam))))


# ----------------------------------------------------------------------------------------
# mode blocks: |Δℐ(m)| by the cascade formula at structured m far beyond the direct range.
# m = C(n-1,k)_r + j means: all rainbow k-subsets of [n-1] plus the first j with maximum n.
# Checked: block ends j = J - t (J = size of block n), block starts, random j, and, for
# n ≤ N2, the ends of the inner blocks (j = number of rainbow (k-1)-sets of [n'] avoiding the
# colour of n, n' < n, minus t).  These are where the integer slack is smallest.


def blocks_case(args):
    k, r, N1, N2, W, nrand = args
    t0 = time.time()
    full = tuple(range(r))
    U, Acoef = comb(r, k) ** (k - 1), comb(r, k - 1) ** k
    rng = random.Random(31 * k + r)
    nchk, viol, tight = 0, [], 0
    minslack_rel = (float('inf'), None)
    for n in range(k, N1 + 1):
        base = cnt(k, full, n - 1, r)
        c = n % r
        A2 = tuple(x for x in full if x != c)
        J = cnt(k - 1, A2, n - 1, r)
        if J == 0:
            continue
        head = cnt(k - 1, full, n - 1, r) if base > 0 else None
        js = {J - t for t in range(W) if J - t >= 1} | {t for t in range(1, W + 1) if t <= J}
        js |= {rng.randint(1, J) for _ in range(nrand)}
        if n <= N2:
            for n2 in range(k - 1, n):
                jj = cnt(k - 1, A2, n2, r)
                js |= {jj - t for t in range(3) if 1 <= jj - t <= J}
        for j in js:
            m = base + j
            D = (head if head is not None else j) + dform(k - 1, A2, j, r)
            nchk += 1
            lhs, rhs = D ** k * U, Acoef * m ** (k - 1)
            if lhs < rhs:
                viol.append((m, D, n, j, dform(k, full, m, r)))
            # integer slack: is D-1 already too small?
            if (D - 1) ** k * U < rhs:
                tight += 1
    return dict(mode='blocks', k=k, r=r, N1=N1, N2=N2, W=W, nrand=nrand, nchk=nchk,
                m_max=cnt(k, full, N1, r), nviol=len(viol), viol=viol[:10], tight=tight,
                secs=round(time.time() - t0, 1))


# ----------------------------------------------------------------------------------------


def main():
    ap = argparse.ArgumentParser()
    sp = ap.add_subparsers(dest='mode', required=True)
    p = sp.add_parser('colex')
    p.add_argument('--k', type=int, required=True)
    p.add_argument('--rmin', type=int, required=True)
    p.add_argument('--rmax', type=int, required=True)
    p.add_argument('--M', type=int, default=10 ** 6)
    p.add_argument('--procs', type=int, default=12)
    p.add_argument('--out', required=True)
    p = sp.add_parser('exhaustive')
    p.add_argument('--k', type=int, required=True)
    p.add_argument('--r', type=int, required=True)
    p.add_argument('--Emax', type=int, default=28)
    p.add_argument('--sizes', default=None, help='explicit comma-separated class sizes; ";" between vectors')
    p.add_argument('--split', type=int, default=0, help='enumerate each ground in 2^split parallel chunks')
    p.add_argument('--procs', type=int, default=12)
    p.add_argument('--out', required=True)
    p = sp.add_parser('anneal')
    p.add_argument('--k', type=int, required=True)
    p.add_argument('--r', type=int, required=True)
    p.add_argument('--sizes', required=True, help='class sizes, ";" between vectors')
    p.add_argument('--runs', type=int, default=8)
    p.add_argument('--steps', type=int, default=200000)
    p.add_argument('--grange', default=None, help='lo,hi: penalise family sizes outside')
    p.add_argument('--procs', type=int, default=12)
    p.add_argument('--out', required=True)
    p = sp.add_parser('swap')
    p.add_argument('--k', type=int, required=True)
    p.add_argument('--r', type=int, required=True)
    p.add_argument('--sizes', required=True, help='class sizes, ";" between vectors')
    p.add_argument('--ms', required=True, help='family sizes, comma-separated')
    p.add_argument('--runs', type=int, default=4)
    p.add_argument('--steps', type=int, default=200000)
    p.add_argument('--procs', type=int, default=6)
    p.add_argument('--out', required=True)
    p = sp.add_parser('blocks')
    p.add_argument('--cases', required=True, help='k,r,N1,N2 separated by ";"')
    p.add_argument('--W', type=int, default=30)
    p.add_argument('--nrand', type=int, default=10)
    p.add_argument('--procs', type=int, default=6)
    p.add_argument('--out', required=True)
    p = sp.add_parser('table')
    p.add_argument('files', nargs='+')
    a = ap.parse_args()

    if a.mode == 'colex':
        jobs = [(a.k, r, a.M, True) for r in range(a.rmin, a.rmax + 1) if r > a.k]
        with Pool(a.procs) as pool, open(a.out, 'a') as fh:
            for res in pool.imap_unordered(colex_case, jobs):
                fh.write(json.dumps(res) + '\n')
                fh.flush()
                print(f"k={res['k']} r={res['r']} M={res['M']} viol={res['nviol']} "
                      f"eqs={len(res['eqs'])} expected={res['eqs_expected']} "
                      f"rho_min_noneq={res['rho_min_noneq']} xchk_bad={res['xchk']['bad']} "
                      f"{res['secs']}s", flush=True)
    elif a.mode == 'exhaustive':
        exe = build_c()
        if a.sizes:
            vecs = [tuple(int(x) for x in s.split(',')) for s in a.sizes.split(';')]
        else:
            vecs = class_vectors(a.k, a.r, a.Emax)
        print(f'{len(vecs)} ground vectors; total 2^E = '
              f'{sum(2 ** ek(v, a.k - 1) for v in vecs):.3e}', flush=True)
        jobs = [(exe, a.k, a.r, v) for v in vecs]
        if a.split:
            # one ground at a time, its 2^split chunks in parallel, minima merged
            results = []
            with Pool(a.procs) as pool:
                for v in vecs:
                    t0 = time.time()
                    parts = pool.map(run_c, [(exe, a.k, a.r, v, a.split, ch)
                                             for ch in range(2 ** a.split)])
                    E, T, faces, _ = parts[0]
                    best = {g: min(p[3][g] for p in parts) for g in range(T + 1)}
                    res = exhaustive_case((exe, a.k, a.r, v), pre=(E, T, faces, best))
                    res['split'] = a.split
                    res['secs'] = round(time.time() - t0, 1)
                    results.append(res)
            jobs = []
        else:
            results = None
        with Pool(a.procs) as pool, open(a.out, 'a') as fh:
            for res in (results if results is not None else
                        pool.imap_unordered(exhaustive_case, jobs)):
                fh.write(json.dumps(res) + '\n')
                fh.flush()
                print(f"k={res['k']} r={res['r']} a={res['a']} E={res['E']} T={res['T']} "
                      f"viol={res['nviol']} below_colex={res['n_below_colex']} "
                      f"eq_colex={res['eq_colex']}/{res['T']} eqs={res['eqs']} "
                      f"rho_min_noneq={res['rho_min_noneq']} {res['secs']}s", flush=True)
    elif a.mode == 'anneal':
        vecs = [tuple(int(x) for x in s.split(',')) for s in a.sizes.split(';')]
        gr = tuple(int(x) for x in a.grange.split(',')) if a.grange else None
        starts = ['random', 'submultipartite', 'star', 'fewcolours']
        jobs = [(a.k, a.r, v, a.steps, 7919 * i + 13 * j, starts[i % 4], gr)
                for j, v in enumerate(vecs) for i in range(a.runs)]
        with Pool(a.procs) as pool, open(a.out, 'a') as fh:
            for res in pool.imap_unordered(anneal_run, jobs):
                fh.write(json.dumps(res) + '\n')
                fh.flush()
                print(json.dumps(res), flush=True)
    elif a.mode == 'swap':
        vecs = [tuple(int(x) for x in s.split(',')) for s in a.sizes.split(';')]
        ms = [int(x) for x in a.ms.split(',')]
        jobs = [(a.k, a.r, v, m, a.steps, 104729 * i + 31 * m + j)
                for j, v in enumerate(vecs) for m in ms for i in range(a.runs)]
        with Pool(a.procs) as pool, open(a.out, 'a') as fh:
            for res in pool.imap_unordered(swap_run, jobs):
                if res is None:
                    continue
                fh.write(json.dumps(res) + '\n')
                fh.flush()
                print(json.dumps(res), flush=True)
    elif a.mode == 'blocks':
        jobs = []
        for cs in a.cases.split(';'):
            k, r, N1, N2 = (int(x) for x in cs.split(','))
            jobs.append((k, r, N1, N2, a.W, a.nrand))
        with Pool(a.procs) as pool, open(a.out, 'a') as fh:
            for res in pool.imap_unordered(blocks_case, jobs):
                fh.write(json.dumps(res) + '\n')
                fh.flush()
                print(json.dumps(res), flush=True)
    elif a.mode == 'table':
        for fn in a.files:
            for line in open(fn):
                print(line.strip()[:300])


if __name__ == '__main__':
    main()
