# 2026-12-06: copied into code/oneoff/ from the proof agent's scratch directory (was check_constants.py);
#   see working-notes/ffk-one-step-shadow-conjecture.org, section "Proof", and
#   runs/2026-12-06_ffk51-proof-agent-report.org.
# 2026-12-06: (a) the constant identity closing the induction, for 3 <= k <= r <= 60;
# (b) the skewness lemma used in the spectral proof for k = 3:
#     sum l_i = 0, sum l_i^2 = 1  =>  sum l_i^3 <= (r-2)/sqrt(r(r-1)).
import math, random
from decimal import Decimal, getcontext
getcontext().prec = 50
worst = Decimal(0)
for r in range(3, 61):
    for k in range(3, r + 1):
        C = math.comb
        lhs = (Decimal(1) / k) * (Decimal(C(r - 1, k - 1)) ** (Decimal(k - 2) / (k - 1))) / C(r - 1, k - 2) \
              * (k - 1) * (Decimal(r - k + 1) / r) ** (Decimal(1) / (k - 1))
        rhs = Decimal(C(r, k)) / Decimal(C(r, k - 1)) ** (Decimal(k) / (k - 1))
        worst = max(worst, abs(lhs / rhs - 1))
print("max relative deviation of the constant identity:", worst)
random.seed(3)
bad = 0
for t in range(200000):
    r = random.randint(3, 12)
    l = [random.gauss(0, 1) ** random.choice([1, 3]) for _ in range(r)]
    mu = sum(l) / r
    l = [x - mu for x in l]
    s = math.sqrt(sum(x * x for x in l))
    l = [x / s for x in l]
    if sum(x ** 3 for x in l) > (r - 2) / math.sqrt(r * (r - 1)) + 1e-12:
        bad += 1
print("skewness-lemma violations:", bad)
