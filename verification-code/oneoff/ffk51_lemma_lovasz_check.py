# 2026-12-06: copied into code/oneoff/ from the literature-search agent's scratch directory (was lovasz_check.py);
#   see runs/2026-12-06_ffk51-lemma-literature-search.org.
# 2026-12-06: check (C(y,k)/C(r,k))^(1/k) <= (C(y,k-1)/C(r,k-1))^(1/(k-1)) for real k-1<=y<=r
# generalised binomial C(y,j) = y(y-1)...(y-j+1)/j!; ratio C(y,j)/C(r,j) = prod_{i<j} (y-i)/(r-i)
from fractions import Fraction
import math
worst = None
cnt = 0
for k in range(2, 16):
    for r in range(k, 61):
        N = 600
        for j in range(N+1):
            y = (k-1) + (r-(k-1))*j/N
            a = [(y-i)/(r-i) for i in range(k)]
            lhs = math.prod(a)
            rhs = math.prod(a[:k-1])
            L = lhs**(1/k) if lhs > 0 else 0.0
            R = rhs**(1/(k-1))
            d = R - L
            cnt += 1
            if worst is None or d < worst[0]:
                worst = (d, k, r, y)
print("checked", cnt, "points; min (RHS-LHS) =", worst)
# also: is a_i=(y-i)/(r-i) decreasing in i for y<=r?  (proof of the inequality)
bad=0
for k in range(2,16):
    for r in range(k,61):
        for j in range(601):
            y=(k-1)+(r-(k-1))*j/600
            a=[(y-i)/(r-i) for i in range(k)]
            if any(a[i+1]>a[i]+1e-15 for i in range(k-1)): bad+=1
print("non-monotone cases:", bad)
