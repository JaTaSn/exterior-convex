# Certificate of Existence — references cited in "A Maclaurin inequality on the faces of a simplex"

*Written 2026-12-23 by Claude (Claude Code, Opus 5.6) for the version prepared
for arXiv that day (`articles/maclaurin-simplex-faces/`).*

Same purpose as the other certificates in this directory. The paper was written with substantial AI
assistance and its references were found by language models, so this file records, for each of the
fifteen works cited, that it exists and, for each place where the paper cites a particular theorem or
page, the passage relied on.

## Method

- **Existence.** For the thirteen works with a DOI, the authors, title, journal, volume, pages and year were read
  from Crossref on 2026-12-23 and agree with the bibliography, with two notes: Crossref gives 2014, the
  year of online publication, for Chong's paper, whose volume 42(1) is dated 2015; and only the first
  page for Frankl, Füredi and Kalai. The five arXiv identifiers were looked up in the arXiv API the
  same day and have the titles stated.
- **Passages** are quoted from copies held by the author. Mathematics is transcribed into Unicode; the
  words are verbatim. Two of the papers (Sós–Straus; Frankl–Füredi–Kalai) were read from page images.
- **Not held** means that no copy was consulted. Those works are cited for a well-known result as a
  whole, with no page or theorem number, except where stated.

## Works consulted

**[SS82] Sós, Straus, *Extremals of functions on graphs with applications to graphs and hypergraphs*,
J. Combin. Theory Ser. B 32 (1982) 246–257.** Journal version held.
- Theorem 1.2, p. 248: "max_x f_G(x) = C(k,l+1)/C(k,l)^{(l+1)/l}, where k is the order of a maximal clique
  K of G. This maximum is attained by attaching weights C(k,l)^{−1/l} to the l-subgraphs of K and weight 0
  to all other complete l-subgraphs."
- The Transfer Lemma, p. 248: "Since the simple idea used in Lemma 1.1 is the transfer of the values of
  one set of variables to another set of variables, we shall refer to this lemma as the Transfer Lemma."
- The step this paper supplies, p. 249: "It is now easy to see that f_G is maximal if all H_l ⊂ H_k are
  given equal weight, C(k,l)^{−1/l}, which yields f_G(x) = C(k,l+1)/C(k,l)^{(l+1)/l}." No argument is given
  for it. The paper quotes the sentence up to "equal weight".
- The corollary on clique numbers, p. 249: "Let L_l denote the number of complete l-subgraphs of a graph
  G. Then, if L_{k+1} = 0, we have L_{l+1} ≤ C(k,l+1) C(k,l)^{−(l+1)/l} L_l^{(l+1)/l}."

**[FFK88] Frankl, Füredi, Kalai, *Shadows of colored complexes*, Math. Scand. 63 (1988) 169–178.**
Journal version held.
- Theorem 1.2, p. 170: "Let ℱ ⊂ C(V,k) be an r-colored family, |ℱ| = m. Then (i) |Δℱ| ≥ ∂ʳ_k(m). (ii)
  |Δ_lℱ| ≥ ∂ʳ_{k|l}(m). Moreover, these bounds are sharp."
- The universal model, p. 171: "N_i = {n ∈ N : n ≡ i (mod r)}", and "the main object of our study, the set
  of all r-colored k-sets".
- Lovász's theorem, p. 176: "Lovász [6, Problem 13.31] proved that if ℱ ⊂ C(N,k), |ℱ| = C(x,k), x ≥ k
  then |∂_lℱ| ≥ C(x,l) holds for all 1 ≤ l ≤ k."
- Theorem 5.1, p. 176: "Suppose that ℱ ⊂ C(N,k)_r and x ≥ 0 is defined by |ℱ| = C(r,k)x^k. Then for all
  1 ≤ l ≤ k one has (5.1) |∂_lℱ| ≥ C(r,l)x^l."
- The step discussed in the paper's remark, p. 177. After C(r−l,k−l)|∂_lℱ| ≥ C(k,l) ∑_A x(A)^l: "Note that
  y^{l/k} is a concave function and x(A)^l = |ℱ(A)|^{l/k}. Applying the Jensen inequality to the RHS, we
  obtain C(r−l,k−l)|∂_lℱ| ≥ C(k,l)C(r,k)x^l, which is equivalent to (5.1)." For a concave function Jensen's
  inequality gives the opposite direction. The case r = k, which follows it on the page, does not use
  this step.

**[Fro10] Frohmader, *Approximations to the Kruskal–Katona theorem*, arXiv:1010.2288 (2010).** Held.
- Theorem 1.4, p. 1: "Let r ≥ k > p > 0 be integers and let Δ be an r-colorable simplicial complex. Then
  f_{p−1}(Δ) ≥ C(r,p) C(r,k)^{−p/k} (f_{k−1}(Δ))^{p/k}. Theorem 1.4 is equivalent to [1, Theorem 5.1]. We
  give a proof that is independent of theirs and simpler." (His [1] is Frankl–Füredi–Kalai.)
- Theorem 2.4 (Lovász), p. 3: "Let Δ be a simplicial complex and let k > p > 0 be integers. If f_{k−1}(Δ)
  = C(x,k) for x ≥ k − 1, then f_{p−1}(Δ) ≥ C(x,p)."
- Lemma 3.4, p. 7, is the asymptotic statement; how it is used, p. 8: "Lemma 3.4 asserts that lim_{m→∞}
  g(m)/m^{p/k} = C(r,p) C(r,k)^{−p/k}." The replication of vertices is his Definition 3.5, p. 8.

**[Riv02] Rivin, *Counting cycles and finite dimensional Lᵖ norms*, Adv. in Appl. Math. 29 (2002)
647–662.** Held as arXiv:math/0111106v1; the theorem number is that of the arXiv version.
- Theorem 3, p. 8: "The maximal value of ∑ x_i^{2p+1} subject to the constraints ∑ x_i² = 1, and ∑ x_i = 0
  is attained at the point where x₁ = √((n−1)/n)", the other coordinates being equal.

**[CY24] Chao, Yu, *Kruskal–Katona-type problems via the entropy method*, J. Combin. Theory Ser. B 169
(2024) 480–506.** Held as arXiv:2307.15379v3; the theorem number is that of the arXiv version.
- Theorem 5.5, p. 17: "Let d be a positive integer, and let H be a complete weighted (d−1)-uniform
  hypergraph where the weights are nonnegative integers. Let N be the total weight of the hyperedges. For
  any d-subset Δ of V(H), define its weight w(Δ) to be the geometric mean of the weights of the d
  hyperedges it contains. Then ∑_Δ w(Δ)^{d/(d−1)} ≤ ((d−1)!)^{1/(d−1)}/d · N^{d/(d−1)}." With d = k and
  weights u(B)^{k−1} this is the inequality without r in the paper, since
  ((k−1)!)^{k/(k−1)}/k! = ((k−1)!)^{1/(k−1)}/k.
- They add, p. 18, that it also follows from "the so-called generalized Hölder's inequality".

**[Cho15] Chong, *Hilbert functions of colored quotient rings and a generalization of the
Clements–Lindström theorem*, J. Algebraic Combin. 42 (2015) 1–23.** Held as arXiv:1403.3158v2; the
section and theorem numbers are those of the arXiv version.
- Section 7.1, p. 16: "Note that Claim 4.2(ii) in [10] is not true, hence the original proof of the
  Frankl-Füredi-Kalai theorem in [10] is incorrect as stated. However, London [16] gave a different (and
  correct) proof, Engel [8, Chap. 8] gave a proof using properties of Macaulay posets, while Mermin and
  Murai [19] gave a proof in the language of monomial ideals, so the statement of the theorem is still
  true."
- Theorem 6.6, p. 15: "For every 1ₙ-colored multicomplex (M, π), there exists a revlex 1ₙ-colored
  multicomplex (M′, π) such that M and M′ have the same f-vector." The Frankl–Füredi–Kalai theorem is
  equivalent to a special case (Section 7.1, p. 15).

**[Koz97] Kozlov, *Convex hulls of f- and β-vectors*, Discrete Comput. Geom. 18 (1997) 421–431.** Journal
version held.
- Conjecture 6.2, p. 430: "The convex hull of the set of f-vectors (resp. β-vectors) of r-colorable
  complexes on n vertices is equal to conv{F₁,…,F_n} (resp. conv{B₁,…,B_n}), where F_i (resp. B_i) denotes
  the f-vector (resp. β-vector) of the complete i-skeleton of the flag complex associated with T_r(n)."

**[Goo14] Goodarzi, *Convex hull of face vectors of colored complexes*, European J. Combin. 36 (2014)
247–250.** Held as arXiv:1210.8390v1; the numbers are those of the arXiv version.
- Theorem 1.1, p. 1: "The convex hull of f-vectors of r-colorable complexes on n vertices is generated by
  the truncations of the clique vector of Turán graph T(n, r)."
- Lemma 2.1, p. 2: "Let g = (g₁,…,g_d) and f = (f₁,…,f_d) be two positive vectors. Then f ∈ C_g if and only
  if f₁ ≤ g₁ and f_i g_j ≤ f_j g_i for all 1 ≤ j < i ≤ d."

## Works not held

Their data were checked on Crossref, except for Lovász's book, which has no DOI.

| work | cited for |
|---|---|
| [MS65] Motzkin, Straus, Canad. J. Math. 17 (1965) 533–540 | the Motzkin–Straus theorem |
| [LW49] Loomis, Whitney, Bull. Amer. Math. Soc. 55 (1949) 961–962 | the Loomis–Whitney inequality |
| [CGFS86] Chung, Graham, Frankl, Shearer, J. Combin. Theory Ser. A 43 (1986) 23–37 | Shearer's lemma |
| [Fin92] Finner, Ann. Probab. 20 (1992) 1893–1901 | his generalisation of Hölder's inequality |
| [Fri04] Friedgut, Amer. Math. Monthly 111 (2004) 749–760 | the same |
| [Lon94] London, Discrete Math. 126 (1994) 217–223 | a proof of the coloured Kruskal–Katona theorem; cited after Chong, quoted above |
| [Lov79] Lovász, *Combinatorial Problems and Exercises*, North-Holland, 1979 | Problem 13.31; number checked only against Frankl–Füredi–Kalai, quoted above, as the paper says |

## What this certificate does not settle

The theorem numbers of Rivin, Chao–Yu, Chong and Goodarzi were not compared with the journal versions.
The bibliography gives the arXiv identifier of each.
