# A Maclaurin inequality on the faces of a simplex

A paper by Jan Snellman, prepared for arXiv in December 2026. It is not part of the series on Hilbert
functions over the exterior algebra that the rest of this repository is about, and it can be read
without it.

- [`maclaurin-simplex-faces.pdf`](maclaurin-simplex-faces.pdf): the paper, with its source `.org`, the
  `.tex` generated from it and its bibliography `.bib`. The `.tex` builds here with `xelatex`, `biber`,
  `xelatex`, `xelatex`. The `.org` does not export here, because its `#+SETUPFILE:` lines point at
  templates outside this repository.
- [`arxiv-submission/`](arxiv-submission/): the arXiv version. The text is the same; it builds with
  pdfLaTeX, the bibliography is inlined in the style of BibTeX, and the date is fixed.
- [`REFERENCE-CERTIFICATE-maclaurin.md`](../../references/REFERENCE-CERTIFICATE-maclaurin.md): for each
  work cited, the check that it exists and the passage relied on.

**What it proves.** Put nonnegative weights u(B) on the (k−1)-element subsets B of an r-element set,
with r ≥ k ≥ 2. Let K be the sum, over all k-element subsets A, of the product of the weights of the k
faces of A, and let S be the sum of the numbers u(B)^{k−1}. Then

    (K / C(r,k))^{1/k}  ≤  (S / C(r,k−1))^{1/(k−1)} ,

with equality for constant weights. This is the step that Sós and Straus (1982) left as "easy to see" in
their generalisation of the Motzkin–Straus theorem. An application is a pair of short proofs of the
Lovász-type bound of Frankl, Füredi and Kalai (1988) for shadows of r-coloured families.

## The Lean files

Three modules in [`lean/ExteriorConvex/Shadows/`](../../lean/ExteriorConvex/Shadows/). They import
Mathlib and each other, and nothing else from the library.

- [`WeightedMaclaurin.lean`](../../lean/ExteriorConvex/Shadows/WeightedMaclaurin.lean): the main
  theorem, `cliqueSum_le`, and its form with powers cleared, `cliqueSum_pow_le`.
- [`LoomisWhitney.lean`](../../lean/ExteriorConvex/Shadows/LoomisWhitney.lean): the discrete
  Loomis–Whitney inequality, `loomisWhitney`.
- [`ColouredShadow.lean`](../../lean/ExteriorConvex/Shadows/ColouredShadow.lean): the shadow bound,
  `card_pow_mul_choose_le`, and its form for all levels, `card_pow_mul_choose_le_iterate`.

What is and is not formalised is set out in [`lean/README.md`](../../lean/README.md), section
"Coloured shadows". To check these files alone:

```sh
cd lean
lake exe cache get
lake build ExteriorConvex.Shadows.ColouredShadow
```

For the axioms, run the following with `lake env lean`; each line should print
`[propext, Classical.choice, Quot.sound]`.

```lean
import ExteriorConvex.Shadows.ColouredShadow
open ExteriorConvex.Shadows
#print axioms cliqueSum_le
#print axioms cliqueSum_pow_le
#print axioms loomisWhitney
#print axioms card_pow_mul_choose_le
#print axioms card_pow_mul_choose_le_iterate
```

## The numerical checks

Plain Python scripts in [`verification-code/oneoff/`](../../verification-code/oneoff/).

- `ffk51_proof_check_lemma.py`, `ffk51_lemma_random_check.py`, `ffk51_proof_check_constants.py`,
  `ffk51_lemma_lovasz_check.py`, `ffk51_proof_check_families.py` and
  `maclaurin_sharpness_integer_check.py` take a few seconds each. What each one checks, and its
  recorded output:
  [`runs/2026-12-22_maclaurin-simplex-checks/`](../../verification-code/runs/2026-12-22_maclaurin-simplex-checks/).
- `ffk51_onestep_check.py` is the large search for a counterexample to the shadow bound, which found
  none. It needs `gcc`. Report and commands:
  [`runs/2026-12-06_ffk51-onestep-check.md`](../../verification-code/runs/2026-12-06_ffk51-onestep-check.md).
