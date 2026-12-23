# 2026-12-06: copied into code/oneoff/ from the proof agent's scratch directory (was check_families.py);
#   see working-notes/ffk-one-step-shadow-conjecture.org, section "Proof", and
#   runs/2026-12-06_ffk51-proof-agent-report.org.
# 2026-12-06: check the reduction (Loomis-Whitney per colour set, m <= K(u), u_B = s_B^(1/(k-1)))
# and the conjecture itself, on random rainbow families and on colex initial segments (exact integers).
import itertools, math, random, sys
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 7)

def colour(n, r):
    return (n - 1) % r + 1

def rainbow(F, r):
    return len({colour(x, r) for x in F}) == len(F)

def shadow(fam):
    sh = set()
    for F in fam:
        for x in F:
            sh.add(tuple(y for y in F if y != x))
    return sh

def conj_ok(m, s, k, r):
    # |Δ|^k C(r,k)^(k-1) >= C(r,k-1)^k m^(k-1), exact integers
    return s ** k * math.comb(r, k) ** (k - 1) >= math.comb(r, k - 1) ** k * m ** (k - 1)

def Kfun(sB, k, r):
    tot = 0.0
    for A in itertools.combinations(range(1, r + 1), k):
        p = 1.0
        for B in itertools.combinations(A, k - 1):
            p *= sB.get(B, 0) ** (1 / (k - 1))
        tot += p
    return tot

viol_conj = viol_lw = viol_K = 0
tests = 0
for trial in range(4000):
    k = random.randint(2, 4)
    r = random.randint(k, 6)
    N = random.randint(r, 4 * r)
    allr = [F for F in itertools.combinations(range(1, N + 1), k) if rainbow(F, r)]
    if not allr:
        continue
    mode = trial % 3
    if mode == 0:
        fam = random.sample(allr, random.randint(1, len(allr)))
    elif mode == 1:  # concentrate on few colour sets
        cs = random.sample(list(itertools.combinations(range(1, r + 1), k)), random.randint(1, min(3, math.comb(r, k))))
        pool = [F for F in allr if tuple(sorted(colour(x, r) for x in F)) in cs]
        if not pool:
            continue
        fam = random.sample(pool, random.randint(1, len(pool)))
    else:  # down-closed-ish: random subset of a small ground set
        sub = random.sample(range(1, N + 1), random.randint(k, N))
        fam = [F for F in allr if set(F) <= set(sub)]
        if not fam:
            continue
    tests += 1
    m = len(fam)
    sh = shadow(fam)
    s = len(sh)
    if not conj_ok(m, s, k, r):
        viol_conj += 1
        print("CONJECTURE VIOLATION", k, r, fam)
    # per colour set
    sB = {}
    for R in sh:
        B = tuple(sorted(colour(x, r) for x in R))
        sB[B] = sB.get(B, 0) + 1
    byA = {}
    for F in fam:
        A = tuple(sorted(colour(x, r) for x in F))
        byA.setdefault(A, []).append(F)
    for A, FA in byA.items():
        prod = 1
        for j in range(k):
            proj = {tuple(sorted(y for y in F if colour(y, r) != A[j])) for F in FA}
            prod *= len(proj)
            B = tuple(a for a in A if a != A[j])
            assert len(proj) <= sB[B]
        if len(FA) ** (k - 1) > prod:
            viol_lw += 1
    if m > Kfun(sB, k, r) * (1 + 1e-12):
        viol_K += 1
print("random families tested:", tests, " conj violations:", viol_conj, " LW violations:", viol_lw, " m>K(u) violations:", viol_K)

# colex initial segments
def colex_list(k, r, N):
    allr = [F for F in itertools.combinations(range(1, N + 1), k) if rainbow(F, r)]
    allr.sort(key=lambda F: tuple(sorted(F, reverse=True)))  # colex: compare max elements first
    return allr

worst = {}
for (k, r, N) in [(3, 4, 24), (3, 5, 25), (3, 6, 24), (4, 5, 20), (4, 6, 18), (3, 3, 18), (2, 3, 30), (5, 6, 14)]:
    L = colex_list(k, r, N)
    sh = set()
    w = float('inf')
    bad = 0
    for m, F in enumerate(L, 1):
        for x in F:
            sh.add(tuple(y for y in F if y != x))
        s = len(sh)
        if not conj_ok(m, s, k, r):
            bad += 1
        val = s / (math.comb(r, k - 1) * (m / math.comb(r, k)) ** ((k - 1) / k))
        w = min(w, val)
    print("colex k=%d r=%d m<=%d: violations %d, min ratio |Δ|/bound = %.6f" % (k, r, len(L), bad, w))
