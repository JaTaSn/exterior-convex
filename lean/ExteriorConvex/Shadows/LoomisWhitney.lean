-- Changelog (newest first)
-- 2026-12-06  Claude-Code (jts-pc, proof agent for the FFK Theorem 5.1 note): created. The
--             discrete Loomis–Whitney inequality for families of finite sets cut up by a
--             colouring (`loomisWhitney`), by induction on the colour set, slicing by the part
--             of one colour; the `n`-factor Hölder step (`sum_prod_rpow_inv_le`) from weighted
--             AM–GM. No sorry, no native_decide.
/-
Copyright (c) 2026 Jan Snellman. All rights reserved.

# The discrete Loomis–Whitney inequality, for coloured families of finite sets

`working-notes/ffk-one-step-shadow-conjecture.org`, step 2 of the proof of the one-step shadow
bound: for a family `ℱ_A` of rainbow sets with colour set `A`, `|A| = k`,

  |ℱ_A|^{k−1} ≤ ∏_{j ∈ A} |π_j(ℱ_A)|,   π_j(F) = F minus its element of colour j.

Mathlib has no discrete Loomis–Whitney (nor Shearer); the grid-lines lemma of
`Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean` is a lintegral statement about a single
function, and routing through it with counting measures would cost more than the direct proof.

## Formulation

A colouring `c : α → κ`; for `j : κ` and a finite set `F ⊆ α`,

* `colourErase c j F = {x ∈ F | c x ≠ j}` (the note's `π_j F`),
* `colourPart c j F = {x ∈ F | c x = j}` (the part of colour `j`).

`loomisWhitney`: for **any** finite `A ⊆ κ` and **any** nonempty finite family `P` of finite subsets
of `α`, `|P|^{|A|−1} ≤ ∏_{j ∈ A} |π_j P|`. No rainbow hypothesis is needed: `F` is the same as the
tuple `((colourPart c j F)_{j ∈ A}, rest)`, so this is Loomis–Whitney on the product of the
"colour-class coordinates" `Finset {x | c x = j}`, with an extra coordinate (the elements whose
colour is outside `A`) that every projection keeps. For rainbow sets with colour set `A` each
coordinate is a single element and it is the classical statement. `loomisWhitney_of_two_le` drops
`P.Nonempty` when `|A| ≥ 2`.

## Proof

Induction on `A` (`Finset.induction_on`), for all `P` at once. For `A = insert a A'`, `n = |A'| ≥ 1`,
slice `P` by the colour-`a` part: for `T` in `P.image (colourPart c a)`,
`P_T = {π_a F | F ∈ P, colourPart c a F = T}` (`slice`). Then

* `F = colourPart c a F ∪ π_a F`, so `π_a` is injective on each fibre and `∑_T |P_T| = |P|`
  (`card_slice`, `card_eq_sum_card_slice`);
* `P_T ⊆ π_a P` (`slice_subset`);
* for `j ∈ A'` (so `j ≠ a`), `π_j P_T ⊆ π_a ({G ∈ π_j P | colourPart c a G = T})`, since `π_a` and
  `π_j` commute and `π_j` keeps the colour-`a` part; summing, `∑_T |π_j P_T| ≤ |π_j P|`
  (`sum_card_image_slice_le`).

The induction hypothesis gives `|P_T|^{n−1} ≤ ∏_{j ∈ A'} |π_j P_T|`, hence
`|P_T| ≤ |π_a P|^{1/n} ∏_{j ∈ A'} |π_j P_T|^{1/n}`; sum over `T` and apply Hölder for the `n`
factors with equal exponents (`sum_prod_rpow_inv_le`, proved from weighted AM–GM
`Real.geom_mean_le_arith_mean_weighted`, since Mathlib's finite-sum Hölder has two factors only):
`|P| ≤ (|π_a P| ∏_{j ∈ A'} |π_j P|)^{1/n}`.
-/
import Mathlib

namespace ExteriorConvex
namespace Shadows

open Finset

/-! ### Hölder for `n` factors with equal exponents `1/n` -/

/-- Generalised Hölder inequality, `n = |s|` factors each with exponent `1/n`:
`∑_{x ∈ t} ∏_{j ∈ s} g_j(x)^{1/n} ≤ ∏_{j ∈ s} (∑_{x ∈ t} g_j(x))^{1/n}` for `g ≥ 0`. From weighted
AM–GM applied to the normalised values `g_j(x) / ∑_y g_j(y)`. -/
theorem sum_prod_rpow_inv_le {ι τ : Type*} (s : Finset ι) (t : Finset τ) (g : ι → τ → ℝ)
    (hg : ∀ j ∈ s, ∀ x ∈ t, 0 ≤ g j x) (hs : s.Nonempty) :
    ∑ x ∈ t, ∏ j ∈ s, g j x ^ ((s.card : ℝ)⁻¹) ≤
      ∏ j ∈ s, (∑ x ∈ t, g j x) ^ ((s.card : ℝ)⁻¹) := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  set θ : ℝ := (s.card : ℝ)⁻¹ with hθ
  have hθpos : 0 < θ := inv_pos.2 hn
  set G : ι → ℝ := fun j => ∑ x ∈ t, g j x with hG_def
  have hG : ∀ j ∈ s, 0 ≤ G j := fun j hj => sum_nonneg fun x hx => hg j hj x hx
  by_cases h0 : ∃ j ∈ s, G j = 0
  · obtain ⟨j, hj, hj0⟩ := h0
    have hz : ∀ x ∈ t, g j x = 0 := (sum_eq_zero_iff_of_nonneg (hg j hj)).1 hj0
    have : ∑ x ∈ t, ∏ i ∈ s, g i x ^ θ = 0 :=
      sum_eq_zero fun x hx => prod_eq_zero hj (by rw [hz x hx, Real.zero_rpow hθpos.ne'])
    rw [this]
    exact prod_nonneg fun i hi => Real.rpow_nonneg (hG i hi) _
  · push Not at h0
    have hGpos : ∀ j ∈ s, 0 < G j := fun j hj => lt_of_le_of_ne (hG j hj) (h0 j hj).symm
    set M : ℝ := ∏ j ∈ s, G j ^ θ with hM
    have hMpos : 0 < M := prod_pos fun j hj => Real.rpow_pos_of_pos (hGpos j hj) _
    have hw : ∑ _j ∈ s, θ = 1 := by
      rw [sum_const, nsmul_eq_mul, hθ, mul_inv_cancel₀ hn.ne']
    have key : ∀ x ∈ t, (∏ j ∈ s, g j x ^ θ) / M ≤ ∑ j ∈ s, θ * (g j x / G j) := by
      intro x hx
      rw [hM, ← prod_div_distrib]
      rw [prod_congr rfl fun j hj => (Real.div_rpow (hg j hj x hx) (hG j hj) θ).symm]
      exact Real.geom_mean_le_arith_mean_weighted s (fun _ => θ) (fun j => g j x / G j)
        (fun _ _ => hθpos.le) hw (fun j hj => div_nonneg (hg j hj x hx) (hG j hj))
    have hsum : ∑ x ∈ t, ∑ j ∈ s, θ * (g j x / G j) = 1 := by
      rw [sum_comm]
      calc ∑ j ∈ s, ∑ x ∈ t, θ * (g j x / G j) = ∑ _j ∈ s, θ :=
            sum_congr rfl fun j hj => by
              rw [← mul_sum, ← sum_div, div_self (hGpos j hj).ne', mul_one]
        _ = 1 := hw
    have h1 : (∑ x ∈ t, ∏ j ∈ s, g j x ^ θ) / M ≤ 1 := by
      rw [sum_div, ← hsum]
      exact sum_le_sum key
    exact (div_le_one hMpos).1 h1

/-! ### Colour parts and colour erasure -/

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

/-- `π_j F = {x ∈ F | c x ≠ j}`: `F` with its elements of colour `j` deleted. -/
def colourErase (c : α → κ) (j : κ) (F : Finset α) : Finset α := F.filter fun x => c x ≠ j

/-- `{x ∈ F | c x = j}`: the part of `F` of colour `j`. -/
def colourPart (c : α → κ) (j : κ) (F : Finset α) : Finset α := F.filter fun x => c x = j

theorem colourPart_union_colourErase (c : α → κ) (a : κ) (F : Finset α) :
    colourPart c a F ∪ colourErase c a F = F :=
  filter_union_filter_not_eq _ F

omit [DecidableEq α] in
theorem colourErase_comm (c : α → κ) (a j : κ) (F : Finset α) :
    colourErase c a (colourErase c j F) = colourErase c j (colourErase c a F) := by
  ext x; simp only [colourErase, mem_filter]; tauto

omit [DecidableEq α] in
theorem colourPart_colourErase (c : α → κ) {a j : κ} (h : j ≠ a) (F : Finset α) :
    colourPart c a (colourErase c j F) = colourPart c a F := by
  ext x
  simp only [colourPart, colourErase, mem_filter]
  constructor
  · rintro ⟨⟨hx, -⟩, hc⟩; exact ⟨hx, hc⟩
  · rintro ⟨hx, hc⟩; exact ⟨⟨hx, fun hj => h (hj.symm.trans hc)⟩, hc⟩

/-- The slice of `P` over the colour-`a` part `T`: `{π_a F | F ∈ P, colourPart c a F = T}`. -/
def slice (c : α → κ) (a : κ) (P : Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  (P.filter fun F => colourPart c a F = T).image (colourErase c a)

theorem card_slice (c : α → κ) (a : κ) (P : Finset (Finset α)) (T : Finset α) :
    (slice c a P T).card = (P.filter fun F => colourPart c a F = T).card := by
  refine card_image_of_injOn fun F hF F' hF' hFF' => ?_
  simp only [coe_filter, Set.mem_ofPred_eq] at hF hF'
  rw [← colourPart_union_colourErase c a F, ← colourPart_union_colourErase c a F', hF.2, hF'.2]
  exact congrArg (T ∪ ·) hFF'

theorem card_eq_sum_card_slice (c : α → κ) (a : κ) (P : Finset (Finset α)) :
    P.card = ∑ T ∈ P.image (colourPart c a), (slice c a P T).card := by
  rw [card_eq_sum_card_image (colourPart c a) P]
  exact sum_congr rfl fun T _ => (card_slice c a P T).symm

theorem slice_nonempty (c : α → κ) (a : κ) (P : Finset (Finset α)) {T : Finset α}
    (hT : T ∈ P.image (colourPart c a)) : (slice c a P T).Nonempty := by
  obtain ⟨F, hF, rfl⟩ := mem_image.1 hT
  exact ⟨colourErase c a F, mem_image.2 ⟨F, mem_filter.2 ⟨hF, rfl⟩, rfl⟩⟩

theorem slice_subset (c : α → κ) (a : κ) (P : Finset (Finset α)) (T : Finset α) :
    slice c a P T ⊆ P.image (colourErase c a) :=
  image_subset_image (filter_subset _ _)

/-- For `j ≠ a`: `π_j P_T ⊆ π_a {G ∈ π_j P | colourPart c a G = T}`. -/
theorem image_slice_subset (c : α → κ) {a j : κ} (h : j ≠ a) (P : Finset (Finset α))
    (T : Finset α) :
    (slice c a P T).image (colourErase c j) ⊆
      ((P.image (colourErase c j)).filter fun G => colourPart c a G = T).image
        (colourErase c a) := by
  intro G hG
  obtain ⟨H, hH, rfl⟩ := mem_image.1 hG
  obtain ⟨F, hF, rfl⟩ := mem_image.1 hH
  obtain ⟨hFP, hFT⟩ := mem_filter.1 hF
  refine mem_image.2 ⟨colourErase c j F, mem_filter.2 ⟨mem_image_of_mem _ hFP, ?_⟩, ?_⟩
  · rw [colourPart_colourErase c h, hFT]
  · exact colourErase_comm c a j F

/-- For `j ≠ a`: `∑_T |π_j P_T| ≤ |π_j P|`. -/
theorem sum_card_image_slice_le (c : α → κ) {a j : κ} (h : j ≠ a) (P : Finset (Finset α))
    (S : Finset (Finset α)) :
    ∑ T ∈ S, ((slice c a P T).image (colourErase c j)).card ≤
      (P.image (colourErase c j)).card := by
  calc ∑ T ∈ S, ((slice c a P T).image (colourErase c j)).card
      ≤ ∑ T ∈ S, ((P.image (colourErase c j)).filter fun G => colourPart c a G = T).card :=
        sum_le_sum fun T _ => (card_le_card (image_slice_subset c h P T)).trans card_image_le
    _ = ((P.image (colourErase c j)).filter fun G => colourPart c a G ∈ S).card :=
        sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ (P.image (colourErase c j)).card := card_filter_le _ _

/-! ### The inequality -/

/-- The analytic core of the induction step. Slices `T ∈ S` of sizes `z T` with
`z_T^n ≤ a · ∏_{j ∈ s} p_j(T)` (`n = |s| ≥ 1`) and `∑_T p_j(T) ≤ q_j` give
`(∑_T z_T)^n ≤ a · ∏_{j ∈ s} q_j`: take `n`-th roots, sum, and apply `sum_prod_rpow_inv_le`. -/
theorem step_real {ι τ : Type*} (s : Finset ι) (S : Finset τ) (hs : s.Nonempty) (z : τ → ℝ)
    (a : ℝ) (p : ι → τ → ℝ) (q : ι → ℝ) (hz : ∀ T ∈ S, 0 ≤ z T) (ha : 0 ≤ a)
    (hp : ∀ j ∈ s, ∀ T ∈ S, 0 ≤ p j T)
    (h1 : ∀ T ∈ S, z T ^ s.card ≤ a * ∏ j ∈ s, p j T)
    (h2 : ∀ j ∈ s, ∑ T ∈ S, p j T ≤ q j) :
    (∑ T ∈ S, z T) ^ s.card ≤ a * ∏ j ∈ s, q j := by
  have hn : s.card ≠ 0 := hs.card_pos.ne'
  have hθ0 : (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := by positivity
  have hq : ∀ j ∈ s, 0 ≤ q j := fun j hj =>
    (sum_nonneg fun T hT => hp j hj T hT).trans (h2 j hj)
  have hT : ∀ T ∈ S, z T ≤ a ^ (s.card : ℝ)⁻¹ * ∏ j ∈ s, p j T ^ (s.card : ℝ)⁻¹ := by
    intro T hTS
    have hprod : 0 ≤ ∏ j ∈ s, p j T := prod_nonneg fun j hj => hp j hj T hTS
    calc z T = (z T ^ s.card) ^ (s.card : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (hz T hTS) hn).symm
      _ ≤ (a * ∏ j ∈ s, p j T) ^ (s.card : ℝ)⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg (hz T hTS) _) (h1 T hTS) hθ0
      _ = a ^ (s.card : ℝ)⁻¹ * ∏ j ∈ s, p j T ^ (s.card : ℝ)⁻¹ := by
          rw [Real.mul_rpow ha hprod, Real.finsetProd_rpow _ _ (fun j hj => hp j hj T hTS)]
  have hX : 0 ≤ a * ∏ j ∈ s, q j := mul_nonneg ha (prod_nonneg hq)
  have hsum : ∑ T ∈ S, z T ≤ (a * ∏ j ∈ s, q j) ^ (s.card : ℝ)⁻¹ := by
    calc ∑ T ∈ S, z T ≤ ∑ T ∈ S, a ^ (s.card : ℝ)⁻¹ * ∏ j ∈ s, p j T ^ (s.card : ℝ)⁻¹ :=
          sum_le_sum hT
      _ = a ^ (s.card : ℝ)⁻¹ * ∑ T ∈ S, ∏ j ∈ s, p j T ^ (s.card : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ a ^ (s.card : ℝ)⁻¹ * ∏ j ∈ s, (∑ T ∈ S, p j T) ^ (s.card : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_prod_rpow_inv_le s S p hp hs) (Real.rpow_nonneg ha _)
      _ ≤ a ^ (s.card : ℝ)⁻¹ * ∏ j ∈ s, q j ^ (s.card : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (prod_le_prod (fun j hj => Real.rpow_nonneg
            (sum_nonneg fun T hT => hp j hj T hT) _) fun j hj => ?_) (Real.rpow_nonneg ha _)
          exact Real.rpow_le_rpow (sum_nonneg fun T hT => hp j hj T hT) (h2 j hj) hθ0
      _ = (a * ∏ j ∈ s, q j) ^ (s.card : ℝ)⁻¹ := by
          rw [Real.mul_rpow ha (prod_nonneg hq), Real.finsetProd_rpow _ _ hq]
  calc (∑ T ∈ S, z T) ^ s.card ≤ ((a * ∏ j ∈ s, q j) ^ (s.card : ℝ)⁻¹) ^ s.card :=
        pow_le_pow_left₀ (sum_nonneg hz) hsum _
    _ = a * ∏ j ∈ s, q j := Real.rpow_inv_natCast_pow hX hn

/-- The induction step: with `n = |A'| ≥ 1` and the induction hypothesis on the slices,
`|P|^n ≤ |π_a P| · ∏_{j ∈ A'} |π_j P|`. -/
theorem loomisWhitney_step (c : α → κ) {a : κ} {A' : Finset κ} (ha : a ∉ A')
    (hA' : A'.Nonempty) (P : Finset (Finset α))
    (ih : ∀ Q : Finset (Finset α), Q.Nonempty →
      (Q.card : ℝ) ^ (A'.card - 1) ≤ ∏ j ∈ A', ((Q.image (colourErase c j)).card : ℝ)) :
    (P.card : ℝ) ^ A'.card ≤
      ((P.image (colourErase c a)).card : ℝ) *
        ∏ j ∈ A', ((P.image (colourErase c j)).card : ℝ) := by
  have hcard : (P.card : ℝ) = ∑ T ∈ P.image (colourPart c a), ((slice c a P T).card : ℝ) := by
    rw [card_eq_sum_card_slice c a P]; push_cast; rfl
  rw [hcard]
  refine step_real A' (P.image (colourPart c a)) hA' (fun T => ((slice c a P T).card : ℝ))
    _ (fun j T => (((slice c a P T).image (colourErase c j)).card : ℝ)) _
    (fun _ _ => by positivity) (by positivity) (fun _ _ _ _ => by positivity) ?_ ?_
  · intro T hTS
    have hih := ih (slice c a P T) (slice_nonempty c a P hTS)
    have hsub : ((slice c a P T).card : ℝ) ≤ ((P.image (colourErase c a)).card : ℝ) := by
      exact_mod_cast card_le_card (slice_subset c a P T)
    obtain ⟨m, hm⟩ : ∃ m, A'.card = m + 1 := ⟨A'.card - 1, by have := hA'.card_pos; omega⟩
    rw [hm, pow_succ, mul_comm]
    rw [hm, Nat.add_sub_cancel] at hih
    exact mul_le_mul hsub hih (by positivity) (by positivity)
  · intro j hj
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    exact_mod_cast sum_card_image_slice_le c hja P _

/-- **Discrete Loomis–Whitney inequality**, real form: for any finite set `A` of colours and any
nonempty finite family `P` of finite sets, `|P|^{|A|−1} ≤ ∏_{j ∈ A} |π_j P|`. -/
theorem loomisWhitney_real (c : α → κ) (A : Finset κ) :
    ∀ P : Finset (Finset α), P.Nonempty →
      (P.card : ℝ) ^ (A.card - 1) ≤ ∏ j ∈ A, ((P.image (colourErase c j)).card : ℝ) := by
  induction A using Finset.induction_on with
  | empty => intro P _; simp
  | insert a A' ha ih =>
    intro P hP
    rw [card_insert_of_notMem ha, Nat.add_sub_cancel, prod_insert ha]
    rcases A'.eq_empty_or_nonempty with rfl | hA'
    · simp only [card_empty, pow_zero, prod_empty, mul_one, Nat.one_le_cast]
      exact_mod_cast (hP.image _).card_pos
    · exact loomisWhitney_step c ha hA' P ih

/-- **Discrete Loomis–Whitney inequality**: for any finite set `A` of colours and any nonempty
finite family `P` of finite sets, `|P|^{|A|−1} ≤ ∏_{j ∈ A} |π_j P|`, where
`π_j F = {x ∈ F | c x ≠ j}`. -/
theorem loomisWhitney (c : α → κ) (A : Finset κ) (P : Finset (Finset α)) (hP : P.Nonempty) :
    P.card ^ (A.card - 1) ≤ ∏ j ∈ A, (P.image (colourErase c j)).card := by
  have h := loomisWhitney_real c A P hP
  exact_mod_cast h

/-- Loomis–Whitney without the nonemptiness hypothesis, for `|A| ≥ 2`. -/
theorem loomisWhitney_of_two_le (c : α → κ) {A : Finset κ} (hA : 2 ≤ A.card)
    (P : Finset (Finset α)) :
    P.card ^ (A.card - 1) ≤ ∏ j ∈ A, (P.image (colourErase c j)).card := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · rw [card_empty, zero_pow (by omega)]; exact Nat.zero_le _
  · exact loomisWhitney c A P hP

end Shadows
end ExteriorConvex
