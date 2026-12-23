#!/usr/bin/env python3
"""Example ex-sharp of "A Maclaurin inequality on the faces of a simplex": the integer form is tight.

Changelog (newest first)
2026-12-22  Claude-Code (Opus 5.6), jts-pc: created. The check was made on 2026-12-06 without a script
            on file; this one replaces it.

r = 4, k = 3, colour classes of sizes x+1, x, x, x, and F = all rainbow 3-sets. Then
|F| = 4x^3 + 3x^2 and |dF| = 6x^2 + 3x, and the bound of Proposition prop-onestep, with powers cleared, is
    |F|^2 * C(4,2)^3 <= C(4,3)^2 * s^3        for a shadow of size s.
For 1 <= x <= 20000 this checks, in exact integers, that s = |dF| satisfies it and s = |dF| - 1 does not,
so that |dF| is the least integer the bound allows. The two counts are also checked by enumeration for
small x.
"""
from itertools import combinations, product
from math import comb

X = 20000


def allowed(f, s):
    return f**2 * comb(4, 2)**3 <= comb(4, 3)**2 * s**3


for x in range(1, 5):
    classes = [[(c, i) for i in range(n)] for c, n in enumerate((x + 1, x, x, x))]
    fam = [frozenset(t) for A in combinations(classes, 3) for t in product(*A)]
    shadow = {F - {v} for F in fam for v in F}
    assert (len(fam), len(shadow)) == (4*x**3 + 3*x**2, 6*x**2 + 3*x), x

bad = [x for x in range(1, X + 1)
       if not allowed(4*x**3 + 3*x**2, 6*x**2 + 3*x) or allowed(4*x**3 + 3*x**2, 6*x**2 + 3*x - 1)]
print(f"counts confirmed by enumeration for 1 <= x <= 4")
print(f"1 <= x <= {X}: {len(bad)} exceptions to 'the shadow is the least integer allowed'", bad[:5])
print("PASS" if not bad else "FAIL")
