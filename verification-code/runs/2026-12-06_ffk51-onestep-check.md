# 2026-12-06 — FFK Theorem 5.1 for r > k: trying to break the one-step coloured Lovász bound

Run on jts-pc (12 cores), Python 3.12.12, gcc 16.2.1, by a Claude Opus 5.5 subagent on
2026-12-06, 19:36–20:08.
Script: `code/oneoff/ffk51_onestep_check.py`. Its modes are `colex`, `blocks`, `exhaustive`,
`anneal` and `swap`.
The raw JSON-lines output went to the session scratchpad. It is not kept, but every number below
can be regenerated with the commands at the end.

## The statement under test

Fix r > k ≥ 2. Colour n ∈ ℕ by its residue mod r. ℳ(k, r) is the set of rainbow k-subsets of ℕ.
ℐ(m) = ℐ(m, k, r) is the set of the first m members of ℳ(k, r) in colex order. The conjecture is
the bound |Δℱ| ≥ C(r,k−1)·(|ℱ|/C(r,k))^((k−1)/k). Every decision below uses its exact integer
form:

    |Δℱ|^k · C(r,k)^(k−1)  ≥  C(r,k−1)^k · |ℱ|^(k−1)

Three quantities are used throughout:

- **ρ(m)** = |Δℐ(m)| / [C(r,k−1)·(m/C(r,k))^((k−1)/k)]. This is the only quantity computed in
  floating point, and it is only reported, never used to decide anything.
- **d(m)** is the least integer shadow size that satisfies the bound at size m.
- **s(m)** = |Δℐ(m)| − d(m) is the *integer slack*. When s(m) = 0, a shadow one smaller would
  already violate the bound. Such an m is called *tight* below.

Further notation:

- C(n,k)_r is the number of rainbow k-subsets of [n].
- An *equality point* is a size m = C(r,k)·x^k.
- A *ground* is a vertex set split into r colour classes of given sizes a = (a₁, …, a_r). A
  family "lives on" the ground formed by the union of its members.

## Verdict

**No counterexample was found.** There was no violation of the integer inequality anywhere, in
any of the five searches below (A, A′, B, C, C′):

- **A and A′** check colex initial segments. They rely on Theorem 1.2 for their reach to all
  families.
- **B is exact and does not use Theorem 1.2.** It covers every family on every small ground.
- **C and C′ (heuristic) do not use Theorem 1.2.**

Equality held at exactly the predicted sizes m = C(r,k)·x^k and nowhere else.

Every exact minimum from B and every family found in C and C′ had a shadow of at least
|Δℐ(m)|. So Theorem 1.2 survived as well.

## How the computations work, and how they were validated

**A. Colex initial segments (`colex`).** ℳ(k, r) is generated in colex order, by increasing
maximum element n. Within one value of n, the members are {n} ∪ R, where R runs over the
rainbow (k−1)-subsets of [n−1] that avoid the colour of n, in colex order. The shadow is a hash
set of bitmasks and grows by at most k sets per new member. At every m it checks:

- the inequality, against d(m), which is maintained incrementally;
- exact equality.

**A′. Cascade formula (`blocks`).** This is a second, independent way to compute |Δℐ(m)|. Write
m = C(n−1,k)_r + j with 1 ≤ j ≤ J, where J is the number of members whose maximum is n. Then

    |Δℐ(m)| = C(n−1,k−1)_r + |Δ ℐ′(j)|,

where ℐ′(j) is the first j members of the (k−1)-uniform rainbow family on the colours other
than the colour of n. If [n−1] has no rainbow k-set yet, the first term is j instead.

Validation of A and A′:

- The generator's order agreed with a brute-force colex sort.
- Both shadow computations agreed with brute-force shadows at every m, in seven cases up to
  n = 14.
- In every A run, the formula agreed with the hash-set value at about 6 000 sampled m per case:
  all m ≤ 3000, 3000 random m, and every equality point ±1. That is 295 568 comparisons in all,
  with 0 mismatches.
- The block formula agreed with the direct value at every m in three test cases.

**B. Exhaustive minimum shadow on small grounds (`exhaustive`, a C helper).** The C helper
enumerates every subset S of the rainbow (k−1)-sets of the ground, in Gray-code order. For each
S it counts g(S), the number of rainbow k-sets all of whose (k−1)-subsets lie in S. The true
minimum shadow over *all* families of size m on that ground is then min{ |S| : g(S) ≥ m }. On
each ground, B checks two things:

- the inequality for that minimum, at every m up to the number of rainbow k-sets;
- whether the minimum is ≥ |Δℐ(m)|.

Which grounds were enumerated:

- **All grounds with e_{k−1}(a) ≤ E_max.** Only the maximal class-size vectors need to be run,
  because a family on a smaller ground also lives on a larger one. This covers every family
  whose ground has e_{k−1}(a) ≤ E_max.
- **Four larger grounds for (3,4).** These were split into 64 parallel chunks.

Validation of B:

- Seven tiny grounds were also enumerated over *all families*, not via the closure g(S). They
  gave identical minima.
- Two grounds with 20 rainbow k-sets each, (2,2,2,1) for (3,4) and (1,1,1,1,1,1) for (3,6), were
  brute-forced over all 2²⁰ families. They gave identical minima.
- Split and unsplit enumerations agreed.
- A Python re-check of any violating witness was built in. It was never triggered.

**C. Annealing over candidate shadows (`anneal`).** This is simulated annealing over S on a
ground. The family is all rainbow k-sets whose (k−1)-subsets all lie in S. The objective is
log(|S|^k·C(r,k)^(k−1) / (C(r,k−1)^k·g^(k−1))). At the end, the best state is re-evaluated
exactly using the true shadow of its family.

- There were four kinds of start: random S, complete sub-multipartite, star around one vertex,
  and few colours.
- Some runs were free-size. Others had a penalty that holds |ℱ| inside a narrow window.

**C′. Fixed-size swap search (`swap`).** |ℱ| = m is held exactly. A move swaps one member for a
non-member, and the objective is |Δℱ| (Metropolis acceptance). There were two kinds of start:

- a random m-family;
- a "compact" family: the first m sets in colex order, after a random relabelling of the
  vertices.

## A. Colex initial segments, every m ≤ M

Columns:

- **eq. points**: the number of m with exact equality. In every case this set is exactly
  { C(r,k)x^k ≤ M }.
- **min ρ−1**: the minimum of ρ − 1 over the m that are not equality points.
- **tight m**: the number of non-equality m with s(m) = 0.

| k | r | M | eq. points | viol. | min ρ−1 | tight m |
|---|---|---|---|---|---|---|
| 2 | 3 | 1e7 | 1825 | 0 | 1.7e-08 | 9998175 |
| 2 | 4 | 1e7 | 1290 | 0 | 1.9e-08 | 9998710 |
| 2 | 5 | 1e7 | 1000 | 0 | 2.0e-08 | 9999000 |
| 2 | 6 | 1e7 | 816 | 0 | 2.1e-08 | 9999184 |
| 2 | 7 | 1e7 | 690 | 0 | 2.1e-08 | 9999310 |
| 2 | 8 | 1e7 | 597 | 0 | 2.2e-08 | 9998805 |
| 2 | 9 | 1e7 | 527 | 0 | 2.2e-08 | 9997365 |
| 2 | 10 | 1e7 | 471 | 0 | 2.3e-08 | 9997172 |
| 3 | 4 | 1e8 | 292 | 0 | 6.7e-09 | 117712 |
| 3 | 5 | 1e8 | 215 | 0 | 6.7e-09 | 104760 |
| 3 | 6 | 1e7 | 79 | 0 | 6.8e-08 | 19585 |
| 3 | 7 | 1e7 | 65 | 0 | 6.9e-08 | 16397 |
| 3 | 8 | 1e7 | 56 | 0 | 6.8e-08 | 13267 |
| 3 | 9 | 1e7 | 49 | 0 | 6.7e-08 | 11027 |
| 3 | 10 | 1e7 | 43 | 0 | 7.0e-08 | 9503 |
| 3 | 11 | 1e7 | 39 | 0 | 6.8e-08 | 8663 |
| 3 | 12 | 1e7 | 35 | 0 | 7.1e-08 | 7647 |
| 3 | 13 | 1e7 | 32 | 0 | 7.1e-08 | 6966 |
| 3 | 14 | 1e7 | 30 | 0 | 6.8e-08 | 6606 |
| 3 | 15 | 1e7 | 28 | 0 | 6.7e-08 | 6068 |
| 3 | 16 | 1e7 | 26 | 0 | 6.8e-08 | 5709 |
| 4 | 5 | 1e8 | 66 | 0 | 7.9e-09 | 1431 |
| 4 | 6 | 1e7 | 28 | 0 | 8.1e-08 | 379 |
| 4 | 7 | 1e7 | 23 | 0 | 7.7e-08 | 354 |
| 4 | 8 | 1e7 | 19 | 0 | 8.2e-08 | 304 |
| 4 | 9 | 1e7 | 16 | 0 | 9.1e-08 | 256 |
| 4 | 10 | 1e7 | 14 | 0 | 9.3e-08 | 236 |
| 4 | 11 | 1e7 | 13 | 0 | 8.0e-08 | 234 |
| 4 | 12 | 1e7 | 11 | 0 | 1.0e-07 | 187 |
| 5 | 6 | 1e7 | 17 | 0 | 9.4e-08 | 65 |
| 5 | 7 | 1e7 | 13 | 0 | 1.0e-07 | 60 |
| 5 | 8 | 1e7 | 11 | 0 | 8.9e-08 | 55 |
| 5 | 9 | 1e7 | 9 | 0 | 1.1e-07 | 54 |
| 5 | 10 | 1e7 | 8 | 0 | 9.7e-08 | 48 |
| 6 | 7 | 1e7 | 10 | 0 | 1.2e-07 | 17 |
| 6 | 8 | 1e7 | 8 | 0 | 1.1e-07 | 17 |
| 6 | 9 | 1e7 | 7 | 0 | 8.4e-08 | 18 |
| 6 | 10 | 1e7 | 6 | 0 | 8.5e-08 | 15 |
| 7 | 8 | 1e7 | 7 | 0 | 1.3e-07 | 5 |
| 7 | 9 | 1e7 | 5 | 0 | 3.0e-07 | 4 |
| 7 | 10 | 1e7 | 5 | 0 | 9.1e-08 | 7 |
| 8 | 9 | 1e7 | 5 | 0 | 2.5e-07 | 2 |
| 8 | 10 | 1e7 | 4 | 0 | 3.0e-07 | 2 |
| 9 | 10 | 1e7 | 4 | 0 | 3.4e-07 | 0 |

The rows (3,4), (3,5) and (4,5) are from the runs with M = 10⁸. These three were also run with
M = 10⁷, with the same outcome. The largest maximum element reached was n = 5478 for (2,3),
n = 1170 for (3,4), n = 335 for (4,5) and n = 47 for (9,10).

The "min ρ−1" column says little on its own. For every k ≥ 3, in every interval between
consecutive equality points, the minimum of ρ is at m₀ − 1, just below the right-hand equality
point m₀. The shadow there already equals that of the complete balanced family, so
ρ − 1 ≈ (k−1)/(k·m₀). Part D below looks at the minimum away from these points.

The (k=2) rows are a check of the code against a theorem (Maclaurin).

## A′. Cascade formula at structured m far beyond A

For each block n = k, …, N₁, the check is made at m = C(n−1,k)_r + j for:

- the last 30 values of j in the block, up to j = J;
- the first 30 values of j;
- 10 random values of j.

For n ≤ N₂ it is also made at the ends of the inner blocks, minus 0, 1 and 2. These are the
places where the integer slack is smallest.

| k | r | N₁ | N₂ | m up to | checks | viol. | tight |
|---|---|---|---|---|---|---|---|
| 3 | 4 | 100000 | 2000 | 6.2e13 | 11438465 | 0 | 2997349 |
| 3 | 5 | 100000 | 2000 | 8.0e13 | 11738711 | 0 | 2997329 |
| 3 | 6 | 60000 | 1500 | 2.0e13 | 6969304 | 0 | 1796896 |
| 3 | 8 | 60000 | 1500 | 2.4e13 | 7111507 | 0 | 1568561 |
| 3 | 16 | 60000 | 1500 | 3.0e13 | 7322583 | 0 | 561224 |
| 4 | 5 | 30000 | 800 | 6.5e15 | 2847334 | 0 | 179356 |
| 4 | 6 | 30000 | 800 | 9.4e15 | 2880218 | 0 | 149566 |
| 4 | 8 | 20000 | 600 | 2.7e15 | 1859356 | 0 | 74751 |
| 5 | 6 | 10000 | 400 | 7.7e16 | 888632 | 0 | 49111 |
| 5 | 7 | 10000 | 400 | 1.2e17 | 895586 | 0 | 42270 |
| 6 | 7 | 5000 | 300 | 9.3e17 | 457028 | 0 | 20341 |
| 9 | 10 | 2000 | 150 | 5.1e21 | 164621 | 0 | 4260 |

For k = 3, the large "tight" counts come mostly from the block ends, which are the complete
near-balanced families (see D). For k ≥ 4 they come from the 30 checks at the end of each block
that ends at an equality point.

## B. Exact minimum shadow over all families on small grounds

"Grounds" is the number of maximal class-size vectors with e_{k−1}(a) ≤ E_max. "Below colex"
counts the m at which the exhaustive minimum was smaller than |Δℐ(m)|. A non-zero count would
have contradicted Theorem 1.2.

| k | r | E_max | grounds | viol. | below colex | min ρ off eq. |
|---|---|---|---|---|---|---|
| 2 | 3 | 20 | 43 | 0 | 0 | 1.0013 |
| 2 | 4 | 20 | 107 | 0 | 0 | 1.0014 |
| 2 | 5 | 18 | 140 | 0 | 0 | 1.0020 |
| 3 | 4 | 34 | 15 | 0 | 0 | 1.0109 |
| 3 | 5 | 30 | 17 | 0 | 0 | 1.0234 |
| 3 | 6 | 30 | 19 | 0 | 0 | 1.0175 |
| 3 | 7 | 28 | 18 | 0 | 0 | 1.0136 |
| 4 | 5 | 32 | 7 | 0 | 0 | 1.0296 |
| 4 | 6 | 30 | 7 | 0 | 0 | 1.0226 |
| 4 | 7 | 28 | 7 | 0 | 0 | 1.0788 |
| 5 | 6 | 32 | 4 | 0 | 0 | 1.0263 |
| 5 | 7 | 28 | 4 | 0 | 0 | 1.1676 |
| 6 | 7 | 30 | 3 | 0 | 0 | 1.1371 |

Two examples of where the minimum off equality was attained, for the first open case:

- For (3,4) it is ρ = 1.0109, at m = 44 on the ground (3,2,2,2), which is [9].
- For (4,5) it is ρ = 1.0296, at m = 9 on the ground (2,2,1,1,1), which is [7].

For (3,4), four further grounds beyond E_max were enumerated in 64 chunks each:

| class sizes | E | 2^E shadows | k-sets | viol. | below colex | = colex |
|---|---|---|---|---|---|---|
| 3,3,2,2 = [10] | 37 | 1.4e11 | 60 | 0 | 0 | 60/60 |
| 3,3,3,1 | 36 | 6.9e10 | 54 | 0 | 0 | 34/54 |
| 4,2,2,2 | 36 | 6.9e10 | 56 | 0 | 0 | 56/56 |
| 4,3,2,1 | 35 | 3.4e10 | 50 | 0 | 0 | 32/50 |

On every ground that is the class vector of a residue interval [n], the exhaustive minimum
equals |Δℐ(m)| for *every* m up to C(n,k)_r. There were 16 such grounds, among them [6] to [10]
for (3,4), [8] for (3,5) and [7] for (4,5). This is a direct check of Theorem 1.2 on those
grounds.

## C. Heuristic search on larger and unbalanced grounds

Free-size annealing used 8 runs per ground, 3·10⁵ steps each. "Min ratio" is the smallest
value found of |Δℱ|^k C(r,k)^(k−1) / (C(r,k−1)^k |ℱ|^(k−1)), raised to the power 1/k, which
is ρ.

| k | r | class sizes | min ratio (at m) | viol. | below colex |
|---|---|---|---|---|---|
| 3 | 4 | 6,6,6,6 | 1 (864) | 0 | 0 |
| 3 | 4 | 8,8,8,8 | 1 (4) | 0 | 0 |
| 3 | 4 | 10,6,3,1 | 1 (4) | 0 | 0 |
| 3 | 4 | 8,8,8,2 | 1.0260 (160) | 0 | 0 |
| 3 | 4 | 12,4,4,4 | 1 (256) | 0 | 0 |
| 3 | 4 | 9,9,9,1 | 1.1052 (200) | 0 | 0 |
| 3 | 4 | 7,7,2,2 | 1 (4) | 0 | 0 |
| 3 | 4 | 20,3,3,3 | 1 (32) | 0 | 0 |
| 3 | 4 | 5,5,5,4 | 1 (256) | 0 | 0 |
| 3 | 4 | 7,6,5,4 | 1 (4) | 0 | 0 |
| 3 | 5 | 5,5,5,5,5 | 1 (1250) | 0 | 0 |
| 3 | 5 | 8,6,4,2,1 | 1 (10) | 0 | 0 |
| 3 | 5 | 10,3,3,3,3 | 1 (10) | 0 | 0 |
| 3 | 5 | 6,6,6,6,1 | 1.0575 (841) | 0 | 0 |
| 4 | 5 | 4,4,4,4,4 | 1 (1280) | 0 | 0 |
| 4 | 5 | 6,4,3,2,1 | 1.0296 (9) | 0 | 0 |
| 4 | 5 | 5,5,5,5,2 | 1.0451 (1625) | 0 | 0 |
| 3 | 6 | 4,4,4,4,4,4 | 1 (1280) | 0 | 0 |
| 3 | 6 | 7,5,4,3,2,1 | 1 (20) | 0 | 0 |
| 4 | 6 | 3,3,3,3,3,3 | 1 (1215) | 0 | 0 |
| 4 | 6 | 5,4,3,3,2,1 | 1.0574 (794) | 0 | 0 |
| 5 | 6 | 3,3,3,3,3,3 | 1 (1458) | 0 | 0 |
| 5 | 6 | 4,4,4,3,2,1 | 1.1021 (992) | 0 | 0 |
| 3 | 7 | 3,3,3,3,3,3,3 | 1 (945) | 0 | 0 |
| 3 | 7 | 6,4,3,3,2,1,1 | 1.0128 (170) | 0 | 0 |

Every ratio of exactly 1 belonged to a complete balanced family (x, …, x).

In four grounds the annealer did not even reach a known ratio-1 family. Those grounds were
(8,8,8,2), (9,9,9,1), (6,6,6,6,1) and (5,5,5,5,2), and in each of them the only ratio-1
families are small. This is a limitation of the heuristic, not a finding.

**Windowed runs.** These ran with |ℱ| held in [t, t + ⌈t/50⌉], with 14 values of t for (3,4),
8 for (3,5) and 8 for (4,5), 4 runs each, 3·10⁵ steps. The table compares the shadow found with
the colex optimum at the same size.

| k | r | class sizes | runs | = colex | > colex | < colex |
|---|---|---|---|---|---|---|
| 3 | 4 | 8,8,8,8 | 56 | 34 | 22 | 0 |
| 3 | 4 | 10,8,7,6 | 56 | 37 | 19 | 0 |
| 3 | 5 | 5,5,5,5,5 | 32 | 22 | 10 | 0 |
| 3 | 5 | 7,6,5,4,3 | 32 | 20 | 12 | 0 |
| 4 | 5 | 4,4,4,4,4 | 32 | 20 | 12 | 0 |
| 4 | 5 | 6,5,4,3,2 | 32 | 20 | 12 | 0 |

A third batch pinned |ℱ| to single sizes with the same penalty: the tight sizes 20, 81, 208,
425, 756 and 1225, plus 1836. It ran on the grounds (8,8,8,8), (10,10,10,10) and (12,9,8,7).
It found no violation and nothing below colex. The penalty is a poor way to fix a size, though,
and these runs stayed 10–30 % above the colex optimum. That made them too weak to count, and
they were superseded by C′.

**C′. Fixed-size swap search.** This used 6 runs per (ground, m), 2·10⁶ steps each.

| k | r | class sizes | sizes m | runs | = colex | > colex | < colex | viol. |
|---|---|---|---|---|---|---|---|---|
| 3 | 4 | 8,8,8,8 | 20,45,81,150,208,300,425,756 | 48 | 18 | 30 | 0 | 0 |
| 3 | 4 | 12,9,8,7 | 20,45,81,150,208,300,425,756 | 48 | 17 | 31 | 0 | 0 |
| 3 | 5 | 5,5,5,5,5 | 25,56,134,216,400 | 30 | 16 | 14 | 0 | 0 |
| 4 | 5 | 4,4,4,4,4 | 20,79,200,404,800 | 30 | 25 | 5 | 0 | 0 |

The sizes include tight points: 20, 81, 208 and 425 for (3,4), 25 and 56 for (3,5), and 79 and
404 for (4,5).

- **Small m.** The swap search reached the colex optimum in every run with m ≤ 81 for (3,4) and
  m ≤ 56 for (3,5), and in every run at m = 404 for (4,5).
- **Larger m.** For (3,4) at m ≥ 150 it reached the optimum only once (m = 208), and otherwise
  stopped 1–70 sets above it.

It never went below the optimum. At sizes where it reaches the optimum it gives some
independent support for Theorem 1.2. At larger sizes it is weak evidence.

## D. The shape of ρ(m)

**Equality.** Equality holds exactly at m = C(r,k)x^k, in every case and for every x reached.
In each interval between equality points, the deepest point is the plateau just below its right
end, as described under A.

**The minimum away from that plateau.** Here the minimum is taken over the m whose shadow is
still smaller than that of the next equality family. It was found directly for m ≤ 10⁶
(m ≤ 2·10⁶ for (5,6)), for (3,4), (3,8), (4,5) and (5,6).

- **k = 3** (r = 4 and r = 8). It sits exactly at a complete near-balanced family
  m = C(r(x+1)−1, 3)_r, whose class sizes are (x+1, …, x+1, x): one class short. There
  ρ − 1 ≈ c_r/x², with
  - c₄ ≈ 0.0613 (r = 4, x up to 61);
  - c₈ ≈ 0.0147 (r = 8).

  This is Maclaurin's slack for that vector.
- **k = 4, 5.** It sits inside the last block before the equality point, 2x + 2 sets before the
  block ends. Here (ρ − 1)·x² decreases with x: for (4,5) it falls from 0.030 at x = 2 to
  0.0086 at x = 20, and for (5,6) from 0.013 at x = 1 to 0.0012 at x = 11.

**Integer tightness: k = 3 is different from k ≥ 4.**

- **k = 3.** Tight points (s = 0) occur throughout every interval, and their number grows
  roughly linearly in x. For (3,4) there are 25 347 of them up to 10⁷ and 117 712 up to 10⁸.
  They are at, and just below, the ends of the blocks C(n,3)_r. These are complete
  multipartite families with near-balanced classes.

  The reason is that the absolute Maclaurin slack there is bounded. For r = 4 and
  a = (x+1, x, x, x), the shadow is 6x² + 3x, while the bound is 6x² + 3x − 3/8 + O(1/x). So the
  bound is tight in integers infinitely often, far from the equality points. At any of these
  sizes, a family with a shadow one smaller than colex would be a counterexample. B found none
  on its grounds, and by Theorem 1.2 none exists at all.
- **k ≥ 4.** Every tight point lies in the run immediately below an equality point. The one
  exception is the interval between the first two equality points. There, for (4,5), (4,6),
  (4,7), (5,6) and (6,7), at least one of the interval's tight points (at most three in all)
  lies elsewhere. The absolute slack at C(n,k)_r grows like x^(k−3).

**Growth in r for fixed k.** Compared at equal m, the bound gets looser as r grows, apart from
the trivial plateaus:

- For k = 3, the number of tight m up to 10⁷ falls from 25 347 (r = 4) to 5 709 (r = 16).
- At equal m, the dips found under D sit about 1.4 times higher above 1 for r = 8 than for
  r = 4.

Measured per balanced layer x instead, c_r falls with r, because one layer holds more sets when
r is larger.

**Could a stronger inequality hold?** Not in any uniform form:

- A factor (1+ε) is ruled out by equality.
- An additive ε > 0 in the real form is ruled out by the plateau points m₀ − 1, where the real
  slack tends to 0.
- For k = 3, a gain of 1 in the integer form is ruled out at the near-balanced complete
  families.

So the real-exponent bound already looks asymptotically best possible at both kinds of tight
point. Anything stronger would have to track the coloured Kruskal–Katona cascade itself.

## Confidence

**Exact, independent of Theorem 1.2 (tier 1).** The bound holds for every family of rainbow
k-sets on every ground with e_{k−1}(a) ≤ E_max, for the (k, r) and E_max in the B table. For
(3,4) this includes every ground with e₂(a) ≤ 34, plus [10] = (3,3,2,2) and the other three
grounds in the second B table. It covers every size m.

**Exact, for colex initial segments (tier 2).** The integer inequality holds for |Δℐ(m)| at:

- every m ≤ 10⁷ for all 2 ≤ k < r ≤ 10, for k = 3 with r ≤ 16, and for k = 4 with r ≤ 12;
- every m ≤ 10⁸ for (3,4), (3,5) and (4,5);
- 5.46·10⁷ structured sizes (A′), in twelve cases, reaching m ≈ 2·10¹³–8·10¹³ for k = 3 and
  up to 5·10²¹ for (9,10).

Together with Theorem 1.2 (London 1994; Chong 2014, Theorem 6.6), this verifies the conjecture
for all families of those sizes. The two computations of |Δℐ(m)| (hash set and cascade formula)
agree. This is evidence, not proof: the bound is tight in integers infinitely often for k = 3,
and a proof is still needed.

**Heuristic (tier 3).** C and C′ found nothing below the colex value, let alone below the bound.
The searches are imperfect, though. They often stopped above the colex optimum.

## Notes on the runs

The first launch of B crashed because two processes rebuilt the C helper at once. That launch
was discarded, and the build was made atomic: the binary is compiled to a temporary name and
renamed. B was then rerun from scratch.

Two brute-force checks over all families were started and stopped as too slow in Python. They
were on grounds with 25 rainbow k-sets: (2,2,1,1,1) for (3,5) and (2,1,1,1,1,1) for (4,6). The
two smaller grounds run alongside them completed and are reported under B.

## Commands

All commands were run from the scratchpad directory, with S set to the absolute path of
`code/oneoff/ffk51_onestep_check.py`.

```
# A (M = 10^7)
python3 $S colex --k 2 --rmin 3 --rmax 10 --M 10000000 --procs 7 --out A.jsonl
python3 $S colex --k 3 --rmin 4 --rmax 16 --M 10000000 --procs 7 --out A.jsonl
python3 $S colex --k 4 --rmin 5 --rmax 12 --M 10000000 --procs 7 --out A.jsonl
python3 $S colex --k 5 --rmin 6 --rmax 10 --M 10000000 --procs 3 --out A.jsonl
python3 $S colex --k 6 --rmin 7 --rmax 10 --M 10000000 --procs 3 --out A.jsonl
python3 $S colex --k 7 --rmin 8 --rmax 10 --M 10000000 --procs 3 --out A.jsonl
python3 $S colex --k 8 --rmin 9 --rmax 10 --M 10000000 --procs 2 --out A.jsonl
python3 $S colex --k 9 --rmin 10 --rmax 10 --M 10000000 --procs 1 --out A.jsonl
# A, M = 10^8
python3 $S colex --k 3 --rmin 4 --rmax 5 --M 100000000 --procs 2 --out A8.jsonl
python3 $S colex --k 4 --rmin 5 --rmax 5 --M 100000000 --procs 1 --out A8.jsonl
# A'
python3 $S blocks --cases "3,4,100000,2000;3,5,100000,2000;3,6,60000,1500;3,8,60000,1500;3,16,60000,1500;4,5,30000,800;4,6,30000,800;4,8,20000,600;5,6,10000,400;5,7,10000,400;6,7,5000,300;9,10,2000,150" --W 30 --nrand 10 --procs 6 --out BL.jsonl
# B
python3 $S exhaustive --k 3 --r 4 --Emax 34 --procs 3 --out B.jsonl
for kr in '2 3 20' '2 4 20' '2 5 18' '3 5 30' '3 6 30' '3 7 28' '4 5 32' '4 6 30' '4 7 28' '5 6 32' '5 7 28' '6 7 30'; do
  set -- $kr; python3 $S exhaustive --k $1 --r $2 --Emax $3 --procs 2 --out B.jsonl; done
for v in 3,3,2,2 3,3,3,1 4,2,2,2 4,3,2,1; do
  python3 $S exhaustive --k 3 --r 4 --sizes $v --split 6 --procs 6 --out Bbig.jsonl; done
# C, free size (likewise for the other (k, r) and grounds in the C table)
python3 $S anneal --k 3 --r 4 --sizes "6,6,6,6;8,8,8,8;10,6,3,1;8,8,8,2;12,4,4,4;9,9,9,1;7,7,2,2;20,3,3,3;5,5,5,4;7,6,5,4" --runs 8 --steps 300000 --procs 4 --out C.jsonl
# C, windowed: t in 10 20 50 70 150 200 350 420 650 750 1000 1200 1600 1800, w = ceil(t/50)
python3 $S anneal --k 3 --r 4 --sizes "8,8,8,8;10,8,7,6" --runs 4 --steps 300000 --grange $t,$((t+w)) --procs 4 --out Cw.jsonl
#   (3,5) on "5,5,5,5,5;7,6,5,4,3", t in 20 50 120 200 350 500 800 1100
#   (4,5) on "4,4,4,4,4;6,5,4,3,2", t in 20 50 120 250 350 600 900 1100
# C, pinned: t in 20 81 208 425 756 1225 1836
python3 $S anneal --k 3 --r 4 --sizes "8,8,8,8;10,10,10,10;12,9,8,7" --runs 4 --steps 400000 --grange $t,$t --procs 2 --out Cw2.jsonl
# C'
python3 $S swap --k 3 --r 4 --sizes "8,8,8,8;12,9,8,7" --ms 20,45,81,150,208,300,425,756 --runs 6 --steps 2000000 --procs 6 --out SW.jsonl
python3 $S swap --k 3 --r 5 --sizes "5,5,5,5,5" --ms 25,56,134,216,400 --runs 6 --steps 2000000 --procs 6 --out SW.jsonl
python3 $S swap --k 4 --r 5 --sizes "4,4,4,4,4" --ms 20,79,200,404,800 --runs 6 --steps 2000000 --procs 6 --out SW.jsonl
```
