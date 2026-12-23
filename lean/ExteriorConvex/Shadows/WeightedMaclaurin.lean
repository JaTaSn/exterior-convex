-- Changelog (newest first)
-- 2026-12-06  Claude-Code (jts-pc, proof agent for the FFK Theorem 5.1 note): created. The
--             weighted Maclaurin inequality K ≤ C(r,k)·(S/C(r,k−1))^{k/(k−1)} (`cliqueSum_le`)
--             and its power-free form (`cliqueSum_pow_le`), by induction on k through the link of
--             a vertex; step (d) by weighted Hölder plus Cauchy–Schwarz rather than Jensen. No
--             sorry, no native_decide; both theorems depend only on propext, Classical.choice,
--             Quot.sound.
/-
Copyright (c) 2026 Jan Snellman. All rights reserved.

# The weighted Maclaurin inequality for clique sums

`working-notes/ffk-one-step-shadow-conjecture.org`, step 2 ("the lemma"): for a finite set `V`
with `|V| = r`, an integer `2 ≤ k ≤ r`, and weights `u ≥ 0` on the `(k−1)`-subsets of `V`,

  K(u) = ∑_{A ⊂ V, |A| = k} ∏_{B ⊂ A, |B| = k−1} u(B)
    ≤ C(r, k) · (S(u) / C(r, k−1))^{k/(k−1)},   S(u) = ∑_{B ⊂ V, |B| = k−1} u(B)^{k−1}.

It is the clique case of Sós–Straus 1982, Theorem 1.2, whose proof leaves this case as "easy to
see"; equality holds for constant `u`.

| note | here |
|---|---|
| `K(u)`, `S(u)` | `cliqueSum V k u`, `powerSum V k u` (weights on all of `Finset α`; only the `(k−1)`-subsets of `V` matter) |
| the lemma | `cliqueSum_le` (real power `Real.rpow`) |
| the lemma with powers cleared, `K^{k−1} C(r,k−1)^k ≤ C(r,k)^{k−1} S^k` | `cliqueSum_pow_le` |
| (a) `k·K = ∑ᵢ Tᵢ`, `Tᵢ = ∑_{A′} u(A′) wᵢ(A′)` | `cliqueSum_double`, `wᵢ = linkProd` |
| `dᵢ`, `S − dᵢ` = the sets avoiding `i`, `∑ᵢ dᵢ = (k−1)S` | `linkPow`, `powerSum_eq_add`, `sum_linkPow` |
| (b) Hölder, (c) the induction hypothesis on the link `V ∖ {i}` with `yᵢ = u(· ∪ {i})^q` | the `succ` case of `cliqueSum_le_aux` |
| (d) `∑ dᵢ (S − dᵢ)^α ≤ (k−1)((r−k+1)/r)^α S^{k/(k−1)}` | `sum_mul_rpow_le` |
| (e) the constants close | `const_identity`, `cliqueSum_le_of_link` |

The induction runs over `k = m + 2`, for all ground sets at once (`cliqueSum_le_aux`); the link of
a vertex `i` lives on `V.erase i`. Both the base case `k = 2` and the step are routed through
`cliqueSum_le_of_link`, which takes the per-vertex bound `Tᵢ ≤ (S − dᵢ)^α · a · dᵢ` as hypothesis
and does the summation over `i` and the constants.

Step (d) differs from the note: instead of concavity of `t ↦ t (S − t)^α` (Jensen, which would need
derivatives), we write `dᵢ (S − dᵢ)^α` as a weighted sum and apply Mathlib's weighted Hölder
inequality `Real.inner_le_weight_mul_Lp_of_nonneg` with weights `dᵢ` and exponent `k − 1`, giving
`∑ dᵢ (S − dᵢ)^α ≤ D^{1−α} (∑ dᵢ (S − dᵢ))^α` with `D = ∑ dᵢ = (k−1)S`, and then bound
`∑ dᵢ (S − dᵢ) = S·D − ∑ dᵢ² ≤ S·D − D²/r` by Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`).
The base case `k = 2` uses the same two facts with `α = 1`.
-/
import Mathlib

namespace ExteriorConvex
namespace Shadows

open Finset

variable {α : Type*} [DecidableEq α]

/-- The clique sum `K(V, k, u) = ∑_{A ⊂ V, |A| = k} ∏_{B ⊂ A, |B| = k−1} u(B)`. -/
noncomputable def cliqueSum (V : Finset α) (k : ℕ) (u : Finset α → ℝ) : ℝ :=
  ∑ A ∈ V.powersetCard k, ∏ B ∈ A.powersetCard (k - 1), u B

/-- The power sum `S(V, k, u) = ∑_{B ⊂ V, |B| = k−1} u(B)^{k−1}` (natural power). -/
noncomputable def powerSum (V : Finset α) (k : ℕ) (u : Finset α → ℝ) : ℝ :=
  ∑ B ∈ V.powersetCard (k - 1), u B ^ (k - 1)

/-- Splitting the `(m+1)`-subsets of `insert i s` (`i ∉ s`) by whether they contain `i`: those
that do are `insert i C` for the `m`-subsets `C` of `s`. -/
@[to_additive /-- Splitting the `(m+1)`-subsets of `insert i s` (`i ∉ s`) by whether they contain
`i`: those that do are `insert i C` for the `m`-subsets `C` of `s`. -/]
theorem prod_powersetCard_succ_insert' {β : Type*} [CommMonoid β] {i : α} {s : Finset α}
    (hi : i ∉ s) (m : ℕ) (g : Finset α → β) :
    ∏ B ∈ (insert i s).powersetCard (m + 1), g B =
      (∏ B ∈ s.powersetCard (m + 1), g B) * ∏ C ∈ s.powersetCard m, g (insert i C) := by
  rw [powersetCard_succ_insert hi, prod_union, prod_image]
  · intro C hC D hD hCD
    have hiC : i ∉ C := fun h => hi ((mem_powersetCard.1 hC).1 h)
    have hiD : i ∉ D := fun h => hi ((mem_powersetCard.1 hD).1 h)
    simpa [erase_insert hiC, erase_insert hiD] using congrArg (fun X => X.erase i) hCD
  · rw [disjoint_left]
    intro B hB hB'
    obtain ⟨C, -, rfl⟩ := mem_image.1 hB'
    exact hi ((mem_powersetCard.1 hB).1 (mem_insert_self i C))

/-- Double counting: each `(n+1)`-subset `A` of `V` is counted once for each `i ∈ A`, as
`insert i A'` with `A' = A ∖ {i}` an `n`-subset of `V ∖ {i}`. -/
theorem sum_powersetCard_succ_double (V : Finset α) (n : ℕ) (f : Finset α → ℝ) :
    ((n : ℝ) + 1) * ∑ A ∈ V.powersetCard (n + 1), f A =
      ∑ i ∈ V, ∑ A ∈ (V.erase i).powersetCard n, f (insert i A) := by
  rw [mul_sum]
  have h1 : ∀ A ∈ V.powersetCard (n + 1), ((n : ℝ) + 1) * f A = ∑ _i ∈ A, f A := by
    intro A hA
    rw [sum_const, (mem_powersetCard.1 hA).2, nsmul_eq_mul]
    push_cast; ring
  rw [sum_congr rfl h1, sum_comm' (t' := V)
    (s' := fun i => (V.powersetCard (n + 1)).filter (fun A => i ∈ A))]
  · refine sum_congr rfl fun i hi => ?_
    symm
    refine sum_nbij' (fun A => insert i A) (fun A => A.erase i) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      have hA' := mem_powersetCard.1 hA
      have hiA : i ∉ A := fun h => (notMem_erase i V) (hA'.1 h)
      simp only [mem_filter, mem_powersetCard]
      refine ⟨⟨insert_subset hi (hA'.1.trans (erase_subset i V)), ?_⟩, mem_insert_self i A⟩
      rw [card_insert_of_notMem hiA, hA'.2]
    · intro A hA
      simp only [mem_filter, mem_powersetCard] at hA
      simp only [mem_powersetCard]
      refine ⟨erase_subset_erase i hA.1.1, ?_⟩
      rw [card_erase_of_mem hA.2, hA.1.2]; rfl
    · intro A hA
      have hA' := mem_powersetCard.1 hA
      exact erase_insert (fun h => (notMem_erase i V) (hA'.1 h))
    · intro A hA
      simp only [mem_filter] at hA
      exact insert_erase hA.2
    · intro A hA; rfl
  · intro A i
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨⟨hAV, hcard⟩, hiA⟩; exact ⟨⟨⟨hAV, hcard⟩, hiA⟩, hAV hiA⟩
    · rintro ⟨⟨⟨hAV, hcard⟩, hiA⟩, -⟩; exact ⟨⟨hAV, hcard⟩, hiA⟩

/-- `dᵢ = ∑_{B ⊂ V, |B| = m+1, i ∈ B} u(B)^{m+1}`, written over the link: `B = insert i C` with
`C` an `m`-subset of `V ∖ {i}`. -/
noncomputable def linkPow (V : Finset α) (m : ℕ) (u : Finset α → ℝ) (i : α) : ℝ :=
  ∑ C ∈ (V.erase i).powersetCard m, u (insert i C) ^ (m + 1)

/-- `wᵢ(A) = ∏_{C ⊂ A, |C| = m} u(C ∪ {i})`, the part of the clique product of `insert i A` that
involves `i`. -/
noncomputable def linkProd (m : ℕ) (u : Finset α → ℝ) (i : α) (A : Finset α) : ℝ :=
  ∏ C ∈ A.powersetCard m, u (insert i C)

/-- Step (a): `k·K = ∑ᵢ Tᵢ` with `k = m + 2`, `Tᵢ = ∑_{A′ ⊂ V ∖ {i}, |A′| = k−1} u(A′) wᵢ(A′)`. -/
theorem cliqueSum_double (V : Finset α) (m : ℕ) (u : Finset α → ℝ) :
    ((m : ℝ) + 2) * cliqueSum V (m + 2) u =
      ∑ i ∈ V, ∑ A ∈ (V.erase i).powersetCard (m + 1), u A * linkProd m u i A := by
  have h := sum_powersetCard_succ_double V (m + 1)
    (fun A => ∏ B ∈ A.powersetCard (m + 1), u B)
  simp only [cliqueSum, show m + 2 - 1 = m + 1 from rfl]
  push_cast at h
  rw [show (m : ℝ) + 2 = m + 1 + 1 by ring, h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun A hA => ?_
  have hA' := mem_powersetCard.1 hA
  have hiA : i ∉ A := fun h => (notMem_erase i V) (hA'.1 h)
  rw [prod_powersetCard_succ_insert' hiA, ← hA'.2, powersetCard_self, prod_singleton, linkProd]

/-- For `i ∈ V`, `S = (the part over the (k−1)-sets avoiding i) + dᵢ`, with `k = m + 2`. -/
theorem powerSum_eq_add (V : Finset α) (m : ℕ) (u : Finset α → ℝ) {i : α} (hi : i ∈ V) :
    powerSum V (m + 2) u =
      ∑ A ∈ (V.erase i).powersetCard (m + 1), u A ^ (m + 1) + linkPow V m u i := by
  simp only [powerSum, show m + 2 - 1 = m + 1 from rfl, linkPow]
  conv_lhs => rw [← insert_erase hi]
  rw [sum_powersetCard_succ_insert' (notMem_erase i V)]

/-- `∑ᵢ dᵢ = (k−1)·S`, with `k = m + 2`: each `(k−1)`-set is counted once per element. -/
theorem sum_linkPow (V : Finset α) (m : ℕ) (u : Finset α → ℝ) :
    ∑ i ∈ V, linkPow V m u i = ((m : ℝ) + 1) * powerSum V (m + 2) u := by
  simp only [powerSum, show m + 2 - 1 = m + 1 from rfl, linkPow]
  rw [sum_powersetCard_succ_double V m (fun B => u B ^ (m + 1))]

/-- `0 ≤ dᵢ`. -/
theorem linkPow_nonneg (V : Finset α) (m : ℕ) {u : Finset α → ℝ} (hu : ∀ B, 0 ≤ u B) (i : α) :
    0 ≤ linkPow V m u i :=
  sum_nonneg fun _ _ => pow_nonneg (hu _) _

/-- `dᵢ ≤ S` for `i ∈ V`. -/
theorem linkPow_le (V : Finset α) (m : ℕ) {u : Finset α → ℝ} (hu : ∀ B, 0 ≤ u B) {i : α}
    (hi : i ∈ V) : linkPow V m u i ≤ powerSum V (m + 2) u := by
  rw [powerSum_eq_add V m u hi]
  have := sum_nonneg fun A (_ : A ∈ (V.erase i).powersetCard (m + 1)) => pow_nonneg (hu A) (m + 1)
  linarith

omit [DecidableEq α] in
/-- `0 ≤ S`. -/
theorem powerSum_nonneg (V : Finset α) (k : ℕ) {u : Finset α → ℝ} (hu : ∀ B, 0 ≤ u B) :
    0 ≤ powerSum V k u :=
  sum_nonneg fun _ _ => pow_nonneg (hu _) _

omit [DecidableEq α] in
/-- `0 ≤ K`. -/
theorem cliqueSum_nonneg (V : Finset α) (k : ℕ) {u : Finset α → ℝ} (hu : ∀ B, 0 ≤ u B) :
    0 ≤ cliqueSum V k u :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hu _

/-! ### Real-analytic lemmas -/

/-- Cauchy–Schwarz form: `∑ dᵢ (S − dᵢ) ≤ S·D − D²/|s|`, `D = ∑ dᵢ`. -/
theorem sum_mul_sub_le {ι : Type*} (s : Finset ι) (d : ι → ℝ) (S : ℝ) (hs : 0 < s.card) :
    ∑ i ∈ s, d i * (S - d i) ≤ S * (∑ i ∈ s, d i) - (∑ i ∈ s, d i) ^ 2 / s.card := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := d)
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs
  have e : ∑ i ∈ s, d i * (S - d i) = S * ∑ i ∈ s, d i - ∑ i ∈ s, d i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  have : (∑ i ∈ s, d i) ^ 2 / s.card ≤ ∑ i ∈ s, d i ^ 2 := by
    rw [div_le_iff₀ hc]; linarith
  linarith

/-- `Real.inner_le_weight_mul_Lp_of_nonneg` with nonnegativity assumed only on `s`. -/
theorem inner_le_weight_mul_Lp_of_nonneg' {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, w i * f i ≤ (∑ i ∈ s, w i) ^ (1 - p⁻¹) * (∑ i ∈ s, w i * f i ^ p) ^ p⁻¹ := by
  have h := Real.inner_le_weight_mul_Lp_of_nonneg s hp (fun i => max (w i) 0)
    (fun i => max (f i) 0) (fun i => le_max_right _ _) (fun i => le_max_right _ _)
  have e1 : ∀ i ∈ s, max (w i) 0 = w i := fun i hi => max_eq_left (hw i hi)
  have e2 : ∀ i ∈ s, max (f i) 0 = f i := fun i hi => max_eq_left (hf i hi)
  have a1 : ∑ i ∈ s, max (w i) 0 * max (f i) 0 = ∑ i ∈ s, w i * f i :=
    sum_congr rfl fun i hi => by rw [e1 i hi, e2 i hi]
  have a2 : ∑ i ∈ s, max (w i) 0 = ∑ i ∈ s, w i := sum_congr rfl e1
  have a3 : ∑ i ∈ s, max (w i) 0 * max (f i) 0 ^ p = ∑ i ∈ s, w i * f i ^ p :=
    sum_congr rfl fun i hi => by rw [e1 i hi, e2 i hi]
  rwa [a1, a2, a3] at h

/-- Step (d): if `0 ≤ dᵢ ≤ S` and `∑ dᵢ = (m+1)·S` over a set of size `r ≥ m + 1`, then with
`α = 1/(m+1)`, `∑ dᵢ (S − dᵢ)^α ≤ (m+1) · ((r − (m+1))/r)^α · S^{1+α}`. Weighted Hölder (weights
`dᵢ`, exponent `m + 1`) and then Cauchy–Schwarz; no Jensen. -/
theorem sum_mul_rpow_le {ι : Type*} (s : Finset ι) (m : ℕ) (d : ι → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hd : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ S) (hsum : ∑ i ∈ s, d i = ((m : ℝ) + 1) * S)
    (hcard : m + 1 ≤ s.card) :
    ∑ i ∈ s, d i * (S - d i) ^ (1 / ((m : ℝ) + 1)) ≤
      ((m : ℝ) + 1) * (((s.card : ℝ) - (m + 1)) / s.card) ^ (1 / ((m : ℝ) + 1)) *
        S ^ (1 + 1 / ((m : ℝ) + 1)) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set θ : ℝ := 1 / ((m : ℝ) + 1) with hθ
  have hp : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := m.cast_nonneg (α := ℝ); linarith
  have hθinv : ((m : ℝ) + 1)⁻¹ = θ := by rw [hθ, one_div]
  have h := inner_le_weight_mul_Lp_of_nonneg' s hp d (fun i => (S - d i) ^ θ)
    (fun i hi => (hd i hi).1) (fun i hi => Real.rpow_nonneg (sub_nonneg.2 (hd i hi).2) _)
  have e : ∀ i ∈ s, d i * ((S - d i) ^ θ) ^ ((m : ℝ) + 1) = d i * (S - d i) := by
    intro i hi
    rw [← Real.rpow_mul (sub_nonneg.2 (hd i hi).2), hθ, one_div, inv_mul_cancel₀ hm1.ne',
      Real.rpow_one]
  rw [sum_congr rfl e, hsum, hθinv] at h
  have hr : (0 : ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  have hrm : ((m : ℝ) + 1) ≤ s.card := by exact_mod_cast hcard
  set r : ℝ := (s.card : ℝ) with hr_def
  have hCS := sum_mul_sub_le s d S (by omega)
  rw [hsum, ← hr_def] at hCS
  have hE : S * (((m : ℝ) + 1) * S) - (((m : ℝ) + 1) * S) ^ 2 / r =
      ((m : ℝ) + 1) * S * (S * ((r - (m + 1)) / r)) := by
    field_simp
  rw [hE] at hCS
  have hEnn : 0 ≤ ∑ i ∈ s, d i * (S - d i) :=
    sum_nonneg fun i hi => mul_nonneg (hd i hi).1 (sub_nonneg.2 (hd i hi).2)
  have htr : 0 ≤ (r - (m + 1)) / r := div_nonneg (by linarith) hr.le
  have hmS : 0 ≤ ((m : ℝ) + 1) * S := by positivity
  calc ∑ i ∈ s, d i * (S - d i) ^ θ
      ≤ (((m : ℝ) + 1) * S) ^ (1 - θ) * (∑ i ∈ s, d i * (S - d i)) ^ θ := h
    _ ≤ (((m : ℝ) + 1) * S) ^ (1 - θ) * (((m : ℝ) + 1) * S * (S * ((r - (m + 1)) / r))) ^ θ := by
        gcongr
    _ = ((m : ℝ) + 1) * ((r - (m + 1)) / r) ^ θ * S ^ (1 + θ) := by
        rw [Real.mul_rpow hmS (mul_nonneg hS htr), Real.mul_rpow hS htr, Real.rpow_add' hS (by
          rw [hθ]; positivity), Real.rpow_one]
        rw [show (((m : ℝ) + 1) * S) ^ (1 - θ) * ((((m : ℝ) + 1) * S) ^ θ * (S ^ θ *
            ((r - (m + 1)) / r) ^ θ)) = ((((m : ℝ) + 1) * S) ^ (1 - θ) * (((m : ℝ) + 1) * S) ^ θ) *
            (S ^ θ * ((r - (m + 1)) / r) ^ θ) by ring, ← Real.rpow_add' hmS (by ring_nf; norm_num),
          sub_add_cancel, Real.rpow_one]
        ring

/-- The induction hypothesis raised to the power `1/q`: `Z ≤ b (d/c')^q ⟹ Z^{1/q} ≤ b^{1/q} d/c'`. -/
theorem rpow_one_div_le_of_le {Z b d c' q : ℝ} (hZ : 0 ≤ Z) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hc' : 0 < c') (hq : 0 < q) (h : Z ≤ b * (d / c') ^ q) :
    Z ^ (1 / q) ≤ b ^ (1 / q) * (d / c') := by
  calc Z ^ (1 / q) ≤ (b * (d / c') ^ q) ^ (1 / q) := Real.rpow_le_rpow hZ h (by positivity)
    _ = b ^ (1 / q) * ((d / c') ^ q) ^ (1 / q) := Real.mul_rpow hb (by positivity)
    _ = b ^ (1 / q) * (d / c') := by rw [one_div, Real.rpow_rpow_inv (by positivity) hq.ne']

/-- Step (e), the constants: with `b = C(r−1, k−1)`, `c' = C(r−1, k−2)`, `c = C(r, k−1)`,
`e = C(r, k)`, `t = r − k + 1` and `k = m + 2`, the three identities `b r = c t`, `c' r = c (k−1)`,
`e k = c t` turn the bound of steps (a)–(d) into `k · e · (S/c)^{k/(k−1)}`. An equality. -/
theorem const_identity (m : ℕ) (b c c' e t r S : ℝ) (hc : 0 < c) (hr : 0 < r) (ht : 0 ≤ t)
    (hS : 0 ≤ S) (hb : b * r = c * t) (hc' : c' * r = c * ((m : ℝ) + 1))
    (he : e * ((m : ℝ) + 2) = c * t) :
    b ^ (1 - 1 / ((m : ℝ) + 1)) / c' *
        (((m : ℝ) + 1) * (t / r) ^ (1 / ((m : ℝ) + 1)) * S ^ (1 + 1 / ((m : ℝ) + 1))) =
      ((m : ℝ) + 2) * (e * (S / c) ^ (1 + 1 / ((m : ℝ) + 1))) := by
  set θ : ℝ := 1 / ((m : ℝ) + 1) with hθ
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hb' : b = c * (t / r) := by field_simp; linarith
  have hc'' : c' = c * ((m : ℝ) + 1) / r := by field_simp; linarith
  have htr : 0 ≤ t / r := div_nonneg ht hr.le
  have key : (t / r) ^ (1 - θ) * (t / r) ^ θ = t / r := by
    rw [← Real.rpow_add' htr (by ring_nf; norm_num), sub_add_cancel, Real.rpow_one]
  rw [hb', Real.mul_rpow hc.le htr, Real.div_rpow hS hc.le, Real.rpow_sub hc, Real.rpow_one,
    Real.rpow_add hc, Real.rpow_one, hc'']
  have hP : 0 < c ^ θ := Real.rpow_pos_of_pos hc θ
  calc c / c ^ θ * (t / r) ^ (1 - θ) / (c * ((m : ℝ) + 1) / r) *
        (((m : ℝ) + 1) * (t / r) ^ θ * S ^ (1 + θ))
      = ((t / r) ^ (1 - θ) * (t / r) ^ θ) * r * S ^ (1 + θ) / c ^ θ := by
        field_simp
    _ = t * S ^ (1 + θ) / c ^ θ := by rw [key]; field_simp
    _ = (e * ((m : ℝ) + 2)) * S ^ (1 + θ) / (c * c ^ θ) := by rw [he]; field_simp
    _ = ((m : ℝ) + 2) * (e * (S ^ (1 + θ) / (c * c ^ θ))) := by ring

/-! ### Assembly -/

/-- Steps (a), (d), (e) assembled, for `k = m + 2`: the per-vertex bound
`Tᵢ ≤ (S − dᵢ)^α · C(r−1, k−1)^{1−α} · dᵢ / C(r−1, k−2)`, `α = 1/(k−1)`, for every `i ∈ V`
implies the lemma. -/
theorem cliqueSum_le_of_link (V : Finset α) (m : ℕ) (hV : m + 2 ≤ V.card) (u : Finset α → ℝ)
    (hu : ∀ B, 0 ≤ u B)
    (hlink : ∀ i ∈ V, ∑ A ∈ (V.erase i).powersetCard (m + 1), u A * linkProd m u i A ≤
      (powerSum V (m + 2) u - linkPow V m u i) ^ (1 / ((m : ℝ) + 1)) *
        (((V.card - 1).choose (m + 1) : ℝ) ^ (1 - 1 / ((m : ℝ) + 1)) * linkPow V m u i /
          ((V.card - 1).choose m : ℝ))) :
    cliqueSum V (m + 2) u ≤ (V.card.choose (m + 2) : ℝ) *
      (powerSum V (m + 2) u / (V.card.choose (m + 1) : ℝ)) ^ (1 + 1 / ((m : ℝ) + 1)) := by
  obtain ⟨s, hs⟩ : ∃ s, V.card = s + 1 := ⟨V.card - 1, by omega⟩
  have hms : m + 1 ≤ s := by omega
  rw [hs, Nat.add_sub_cancel] at hlink
  rw [hs]
  have hS : 0 ≤ powerSum V (m + 2) u := powerSum_nonneg V _ hu
  have hc'pos : (0 : ℝ) < (s.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hcpos : (0 : ℝ) < ((s + 1).choose (m + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hbnn : (0 : ℝ) ≤ (s.choose (m + 1) : ℝ) := by positivity
  have h1 : ((m : ℝ) + 2) * cliqueSum V (m + 2) u ≤
      (s.choose (m + 1) : ℝ) ^ (1 - 1 / ((m : ℝ) + 1)) / (s.choose m : ℝ) *
        ∑ i ∈ V, linkPow V m u i * (powerSum V (m + 2) u - linkPow V m u i) ^ (1 / ((m : ℝ) + 1)) := by
    rw [cliqueSum_double, mul_sum]
    refine sum_le_sum fun i hi => (hlink i hi).trans (le_of_eq ?_)
    ring
  have h2 := sum_mul_rpow_le V m (linkPow V m u) (powerSum V (m + 2) u) hS
    (fun i hi => ⟨linkPow_nonneg V m hu i, linkPow_le V m hu hi⟩) (sum_linkPow V m u) (by omega)
  rw [hs] at h2
  push_cast at h2
  have ht : (((s : ℝ) + 1) - ((m : ℝ) + 1)) = (s : ℝ) - m := by ring
  rw [ht] at h2
  have hpascal : ((s + 1).choose (m + 1) : ℝ) = (s.choose m : ℝ) + (s.choose (m + 1) : ℝ) := by
    rw [Nat.choose_succ_succ']; push_cast; ring
  have hsucc : (s.choose m : ℝ) * ((s : ℝ) + 1) = ((s + 1).choose (m + 1) : ℝ) * ((m : ℝ) + 1) := by
    have := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq s m)
    push_cast at this
    linarith
  have he : ((s + 1).choose (m + 2) : ℝ) * ((m : ℝ) + 2) =
      ((s + 1).choose (m + 1) : ℝ) * ((s : ℝ) - m) := by
    have h := Nat.choose_succ_right_eq (s + 1) (m + 1)
    rw [show s + 1 - (m + 1) = s - m by omega] at h
    have := congrArg (Nat.cast (R := ℝ)) h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  have hb : (s.choose (m + 1) : ℝ) * ((s : ℝ) + 1) =
      ((s + 1).choose (m + 1) : ℝ) * ((s : ℝ) - m) := by
    rw [hpascal] at hsucc ⊢
    linear_combination -hsucc
  have hsm : (0 : ℝ) ≤ (s : ℝ) - m := by
    have : (m : ℝ) + 1 ≤ s := by exact_mod_cast hms
    linarith
  have hid := const_identity m _ _ _ _ _ _ _ hcpos (by positivity) hsm hS hb hsucc he
  have h3 : ((m : ℝ) + 2) * cliqueSum V (m + 2) u ≤
      ((m : ℝ) + 2) * (((s + 1).choose (m + 2) : ℝ) *
        (powerSum V (m + 2) u / ((s + 1).choose (m + 1) : ℝ)) ^ (1 + 1 / ((m : ℝ) + 1))) := by
    rw [← hid]
    refine h1.trans ?_
    gcongr
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- The lemma for `k = m + 2`, by induction on `m` for all ground sets at once; exponent written
`1 + 1/(m+1) = k/(k−1)`. Base case `k = 2`: the per-vertex bound is an equality. Step: Hölder with
exponents `k − 1` and `q = (k−1)/(k−2)` (step (b)), and the induction hypothesis on `V.erase i`
for `yᵢ(C) = u(insert i C)^q` (step (c)). -/
theorem cliqueSum_le_aux (m : ℕ) : ∀ (V : Finset α) (u : Finset α → ℝ), m + 2 ≤ V.card →
    (∀ B, 0 ≤ u B) →
    cliqueSum V (m + 2) u ≤ (V.card.choose (m + 2) : ℝ) *
      (powerSum V (m + 2) u / (V.card.choose (m + 1) : ℝ)) ^ (1 + 1 / ((m : ℝ) + 1)) := by
  induction m with
  | zero =>
    intro V u hV hu
    refine cliqueSum_le_of_link V 0 hV u hu fun i hi => le_of_eq ?_
    have hS := powerSum_eq_add V 0 u hi
    have hl : ∀ A, linkProd 0 u i A = u {i} := by intro A; simp [linkProd]
    have hd : linkPow V 0 u i = u {i} := by simp [linkPow]
    rw [hS]
    simp only [hl, hd, Nat.cast_zero, zero_add, div_one, Real.rpow_one, sub_self, Real.rpow_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one, add_sub_cancel_right, ← sum_mul]
  | succ m ih =>
    intro V u hV hu
    refine cliqueSum_le_of_link V (m + 1) hV u hu fun i hi => ?_
    rw [show m + 1 + 1 = m + 2 from rfl]
    have hp1 : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 1 + 1 := by push_cast; ring
    rw [hp1]
    have hqpos : (0 : ℝ) < 1 + 1 / ((m : ℝ) + 1) := by positivity
    have hpq : ((m : ℝ) + 1 + 1).HolderConjugate (1 + 1 / ((m : ℝ) + 1)) := by
      rw [Real.holderConjugate_iff_eq_conjExponent (by have := m.cast_nonneg (α := ℝ); linarith)]
      field_simp; ring
    have hw : ∀ A, 0 ≤ linkProd (m + 1) u i A := fun A => prod_nonneg fun _ _ => hu _
    have hH := Real.inner_le_Lp_mul_Lq_of_nonneg ((V.erase i).powersetCard (m + 2)) hpq
      (f := u) (g := linkProd (m + 1) u i) (fun A _ => hu A) (fun A _ => hw A)
    have hSd : ∑ A ∈ (V.erase i).powersetCard (m + 2), u A ^ ((m : ℝ) + 1 + 1) =
        powerSum V (m + 1 + 2) u - linkPow V (m + 1) u i := by
      rw [powerSum_eq_add V (m + 1) u hi, add_sub_cancel_right]
      refine sum_congr rfl fun A _ => ?_
      have := Real.rpow_natCast (u A) (m + 1 + 1)
      push_cast at this
      exact this
    rw [hSd] at hH
    have hcard' : (V.erase i).card = V.card - 1 := card_erase_of_mem hi
    have hy0 : ∀ C, 0 ≤ (fun C => u (insert i C) ^ (1 + 1 / ((m : ℝ) + 1))) C :=
      fun C => Real.rpow_nonneg (hu _) _
    have hIH := ih (V.erase i) (fun C => u (insert i C) ^ (1 + 1 / ((m : ℝ) + 1)))
      (by rw [hcard']; omega) hy0
    have hK : cliqueSum (V.erase i) (m + 2) (fun C => u (insert i C) ^ (1 + 1 / ((m : ℝ) + 1))) =
        ∑ A ∈ (V.erase i).powersetCard (m + 2),
          linkProd (m + 1) u i A ^ (1 + 1 / ((m : ℝ) + 1)) := by
      simp only [cliqueSum, show m + 2 - 1 = m + 1 from rfl, linkProd]
      exact sum_congr rfl fun A _ => Real.finsetProd_rpow _ _ (fun C _ => hu _) _
    have hP : powerSum (V.erase i) (m + 2) (fun C => u (insert i C) ^ (1 + 1 / ((m : ℝ) + 1))) =
        linkPow V (m + 1) u i := by
      simp only [powerSum, show m + 2 - 1 = m + 1 from rfl, linkPow]
      refine sum_congr rfl fun C _ => ?_
      rw [← Real.rpow_mul_natCast (hu _)]
      have : (1 + 1 / ((m : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ) = ((m + 1 + 1 : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [this, Real.rpow_natCast]
    rw [hK, hP, hcard'] at hIH
    have hc'pos : (0 : ℝ) < ((V.card - 1).choose (m + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hroot := rpow_one_div_le_of_le (sum_nonneg fun A _ => Real.rpow_nonneg (hw A) _)
      (by positivity) (linkPow_nonneg V (m + 1) hu i) hc'pos hqpos hIH
    have h1q : 1 / (1 + 1 / ((m : ℝ) + 1)) = 1 - 1 / ((m : ℝ) + 1 + 1) := by
      field_simp; ring
    have hSd0 : 0 ≤ powerSum V (m + 1 + 2) u - linkPow V (m + 1) u i :=
      sub_nonneg.2 (linkPow_le V (m + 1) hu hi)
    calc _ ≤ _ := hH
      _ ≤ (powerSum V (m + 1 + 2) u - linkPow V (m + 1) u i) ^ (1 / ((m : ℝ) + 1 + 1)) *
          (((V.card - 1).choose (m + 2) : ℝ) ^ (1 / (1 + 1 / ((m : ℝ) + 1))) *
            (linkPow V (m + 1) u i / ((V.card - 1).choose (m + 1) : ℝ))) :=
        mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hSd0 _)
      _ = _ := by rw [h1q]; ring

/-! ### The main theorem and its power-free form -/

/-- **The weighted Maclaurin inequality** (the lemma of the FFK Theorem 5.1 note; Sós–Straus
1982, Theorem 1.2, clique case): for `2 ≤ k ≤ |V|` and `u ≥ 0`,
`K(V, k, u) ≤ C(|V|, k) · (S(V, k, u) / C(|V|, k−1))^{k/(k−1)}`. -/
theorem cliqueSum_le (V : Finset α) (k : ℕ) (hk : 2 ≤ k) (hkV : k ≤ V.card)
    (u : Finset α → ℝ) (hu : ∀ B, 0 ≤ u B) :
    cliqueSum V k u ≤ (V.card.choose k : ℝ) *
      (powerSum V k u / (V.card.choose (k - 1) : ℝ)) ^ ((k : ℝ) / (k - 1 : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have e : ((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) - 1) = 1 + 1 / ((m : ℝ) + 1) := by
    push_cast
    have : (m : ℝ) + 2 - 1 = (m : ℝ) + 1 := by ring
    rw [this]
    field_simp
    ring
  rw [e, show m + 2 - 1 = m + 1 from rfl]
  exact cliqueSum_le_aux m V u hkV hu

/-- The weighted Maclaurin inequality with the real power cleared:
`K^{k−1} · C(|V|, k−1)^k ≤ C(|V|, k)^{k−1} · S^k`. -/
theorem cliqueSum_pow_le (V : Finset α) (k : ℕ) (hk : 2 ≤ k) (hkV : k ≤ V.card)
    (u : Finset α → ℝ) (hu : ∀ B, 0 ≤ u B) :
    cliqueSum V k u ^ (k - 1) * (V.card.choose (k - 1) : ℝ) ^ k ≤
      (V.card.choose k : ℝ) ^ (k - 1) * powerSum V k u ^ k := by
  have h := cliqueSum_le V k hk hkV u hu
  have hK := cliqueSum_nonneg V k hu
  have hS := powerSum_nonneg V k hu
  have hc : (0 : ℝ) < (V.card.choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h2 := pow_le_pow_left₀ hK h (k - 1)
  rw [mul_pow, ← Real.rpow_mul_natCast (div_nonneg hS hc.le)] at h2
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have e : (k : ℝ) / (k - 1 : ℝ) * ((k - 1 : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  rw [e, Real.rpow_natCast, div_pow] at h2
  have hck : (0 : ℝ) < (V.card.choose (k - 1) : ℝ) ^ k := pow_pos hc k
  calc cliqueSum V k u ^ (k - 1) * (V.card.choose (k - 1) : ℝ) ^ k
      ≤ (V.card.choose k : ℝ) ^ (k - 1) *
          (powerSum V k u ^ k / (V.card.choose (k - 1) : ℝ) ^ k) *
          (V.card.choose (k - 1) : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right h2 hck.le
    _ = (V.card.choose k : ℝ) ^ (k - 1) * powerSum V k u ^ k := by
        field_simp

end Shadows
end ExteriorConvex
