# Checks for "A Maclaurin inequality on the faces of a simplex", rerun 2026-12-22

Recorded output of the short check scripts, all in `code/oneoff/`, plain Python with no extra
packages, a few seconds each. All pass. The names say `ffk51` after Theorem 5.1 of Frankl, Füredi and
Kalai (1988), where the question came from.

- `ffk51_proof_check_lemma`: the main theorem, and each inequality in its proof, on random and on
  locally optimised weights, for 2 ≤ k ≤ 5 and k ≤ r ≤ 8.
- `ffk51_lemma_random_check`: the main theorem again, by an independent script with hill climbing.
- `ffk51_proof_check_constants`: the identity of constants that closes the induction, for
  3 ≤ k ≤ r ≤ 60 with 50 digits; and the bound on a sum of cubes used in the second proof for k = 3.
- `ffk51_lemma_lovasz_check`: the monotonicity lemma for quotients of binomial coefficients.
- `ffk51_proof_check_families`: the shadow bound (exact integers), Loomis–Whitney, and the finer
  inequality by colour types, on random coloured families and on colex initial segments.
- `maclaurin_sharpness_integer_check`: the sharpness example, for 1 ≤ x ≤ 20000, in exact integers.

The large search for a counterexample to the shadow bound is separate: script
`code/oneoff/ffk51_onestep_check.py`, report `runs/2026-12-06_ffk51-onestep-check.md`, which gives
the commands. It was not rerun in full on 2026-12-22, only started on small cases.
