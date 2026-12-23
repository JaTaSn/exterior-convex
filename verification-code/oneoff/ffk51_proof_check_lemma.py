# 2026-12-06: copied into code/oneoff/ from the proof agent's scratch directory (was check_star.py);
#   see working-notes/ffk-one-step-shadow-conjecture.org, section "Proof", and
#   runs/2026-12-06_ffk51-proof-agent-report.org.
# 2026-12-06: s - d_i now computed directly (float cancellation gave false 'violations' at r = k).
# 2026-12-06: check of the weighted clique inequality (*) and of each step of its inductive proof.
# (*)  K(u) = sum_{A in C([r],k)} prod_{B in C(A,k-1)} u_B  <=  c(k,r) * (sum_B u_B^(k-1))^(k/(k-1)),
#      c(k,r) = C(r,k) / C(r,k-1)^(k/(k-1)).
import itertools, math, random, sys

def c(k, r):
    return math.comb(r, k) / math.comb(r, k - 1) ** (k / (k - 1))

def K(u, k, r):
    tot = 0.0
    for A in itertools.combinations(range(r), k):
        p = 1.0
        for B in itertools.combinations(A, k - 1):
            p *= u[B]
        tot += p
    return tot

def S(u, k):
    return sum(v ** (k - 1) for v in u.values())

def ratio(u, k, r):
    s = S(u, k)
    return K(u, k, r) / (c(k, r) * s ** (k / (k - 1))) if s > 0 else 0.0

def rand_u(k, r, mode):
    Bs = list(itertools.combinations(range(r), k - 1))
    if mode == 0:
        return {B: random.random() for B in Bs}
    if mode == 1:
        return {B: random.random() ** 4 for B in Bs}
    if mode == 2:  # supported on a random sub-ground-set
        z = random.randint(k, r)
        Z = set(random.sample(range(r), z))
        return {B: (random.random() + 0.5 if set(B) <= Z else 0.0) for B in Bs}
    return {B: (1.0 if random.random() < 0.7 else 0.0) * (1 + 0.1 * random.random()) for B in Bs}

def chain(u, k, r):
    """Return the intermediate quantities of the inductive proof (k>=3)."""
    s = S(u, k)
    total = 0.0
    steps = [K(u, k, r)]
    holder_sum = 0.0
    ind_sum = 0.0
    d = []
    for i in range(r):
        rest = [j for j in range(r) if j != i]
        inner = 0.0
        for Ap in itertools.combinations(rest, k - 1):
            w = 1.0
            for C in itertools.combinations(Ap, k - 2):
                w *= u[tuple(sorted(C + (i,)))]
            inner += u[Ap] * w
        di = sum(u[B] ** (k - 1) for B in u if i in B)
        ri = sum(u[B] ** (k - 1) for B in u if i not in B)  # = s - di, computed directly (no cancellation)
        d.append(di)
        total += inner
        # Hoelder bound
        sw = 0.0
        for Ap in itertools.combinations(rest, k - 1):
            w = 1.0
            for C in itertools.combinations(Ap, k - 2):
                w *= u[tuple(sorted(C + (i,)))]
            sw += w ** ((k - 1) / (k - 2))
        holder_sum += ri ** (1 / (k - 1)) * sw ** ((k - 2) / (k - 1))
        ind_sum += ri ** (1 / (k - 1)) * c(k - 1, r - 1) ** ((k - 2) / (k - 1)) * di
    steps.append(total / k)
    steps.append(holder_sum / k)
    steps.append(ind_sum / k)
    jensen = c(k - 1, r - 1) ** ((k - 2) / (k - 1)) / k * r * ((k - 1) * s / r) * (s - (k - 1) * s / r) ** (1 / (k - 1))
    steps.append(jensen)
    steps.append(c(k, r) * s ** (k / (k - 1)))
    return steps, sum(d), (k - 1) * s

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
worst = {}
bad = 0
for k in range(2, 6):
    for r in range(k, 9):
        if math.comb(r, k) * k > 3000:
            continue
        w = 0.0
        for t in range(300):
            u = rand_u(k, r, t % 4)
            w = max(w, ratio(u, k, r))
            if k >= 3:
                st, sd, ks = chain(u, k, r)
                assert abs(st[0] - st[1]) < 1e-9 * max(1, st[0]), (k, r, st)
                assert abs(sd - ks) < 1e-9 * max(1, ks)
                for a, b in zip(st, st[1:]):
                    if a > b * (1 + 1e-9) + 1e-12:
                        bad += 1
                        print("chain violation", k, r, st)
                        break
        # local search (multiplicative hill climbing) from random starts
        for start in range(6):
            u = rand_u(k, r, start % 4)
            if S(u, k) == 0:
                continue
            cur = ratio(u, k, r)
            step = 0.5
            for it in range(1500):
                B = random.choice(list(u))
                old = u[B]
                u[B] = max(0.0, old * math.exp(random.gauss(0, step)) if old > 0 else random.random() * 0.1)
                new = ratio(u, k, r)
                if new >= cur:
                    cur = new
                else:
                    u[B] = old
                if it % 500 == 499:
                    step /= 2
            w = max(w, cur)
        # value at uniform
        one = {B: 1.0 for B in itertools.combinations(range(r), k - 1)}
        worst[(k, r)] = (w, ratio(one, k, r))
for key, val in sorted(worst.items()):
    print(key, "max ratio found %.6f   ratio at uniform %.6f" % val)
print("chain violations:", bad)
