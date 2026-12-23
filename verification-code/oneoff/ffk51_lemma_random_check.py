# 2026-12-06: copied into code/oneoff/ from the literature-search agent's scratch directory (was lemma_random.py);
#   see runs/2026-12-06_ffk51-lemma-literature-search.org.
# 2026-12-06: random + hill-climb sanity check of K(u) <= C(r,k) (S/C(r,k-1))^(k/(k-1))
import itertools, math, random
random.seed(1)
def ratio(u, r, k, faces, ksets):
    K = sum(math.prod(u[B] for B in itertools.combinations(A, k-1)) for A in ksets)
    S = sum(u[B]**(k-1) for B in faces)
    if S == 0: return 0.0
    return K / (math.comb(r,k) * (S/math.comb(r,k-1))**(k/(k-1)))
worst = 0
for (r,k) in [(3,2),(4,2),(4,3),(5,3),(6,3),(5,4),(6,4),(6,5),(7,4)]:
    faces = list(itertools.combinations(range(r), k-1))
    ksets = list(itertools.combinations(range(r), k))
    best = 0
    for trial in range(30):
        u = {B: random.random()**random.choice([1,3,8]) for B in faces}
        cur = ratio(u, r, k, faces, ksets)
        for it in range(1500):
            B = random.choice(faces); old = u[B]
            u[B] = max(0.0, old * math.exp(random.gauss(0, 0.3)) + random.gauss(0,0.02))
            new = ratio(u, r, k, faces, ksets)
            if new >= cur: cur = new
            else: u[B] = old
        best = max(best, cur)
    print(f"r={r} k={k} max ratio found {best:.6f}")
    worst = max(worst, best)
print("overall max ratio", worst)
