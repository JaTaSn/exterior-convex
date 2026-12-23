-- Changelog (newest first)
-- 2026-12-06  Claude-Code (jts-pc, proof agent for the FFK Theorem 5.1 note): created. The
--             shadow bound for rainbow families, one-step form (`card_pow_mul_choose_le`) from
--             discrete Loomis–Whitney and the weighted Maclaurin inequality, and the iterated
--             form (Frankl–Füredi–Kalai 1988, Theorem 5.1: `card_pow_mul_choose_le_iterate`).
--             No sorry, no native_decide.
/-
Copyright (c) 2026 Jan Snellman. All rights reserved.

# The shadow of a coloured family (Frankl–Füredi–Kalai 1988, Theorem 5.1)

`working-notes/ffk-one-step-shadow-conjecture.org`. A colouring `c : α → κ`, `κ` a `Fintype` with
`r = Fintype.card κ` colours. A finite set `F ⊆ α` is *rainbow* if `c` is injective on it;
`IsRainbowFamily c k ℱ` says every member of `ℱ` is a rainbow `k`-set. The shadow is Mathlib's
`∂ ℱ = {F ∖ {a} | a ∈ F ∈ ℱ}` (`Finset.shadow`), and `∂^[j]` its `j`-fold iterate.

| note | here |
|---|---|
| Theorem A, `2 ≤ k ≤ r`: `|ℱ|^{k−1} C(r,k−1)^k ≤ C(r,k)^{k−1} |∂ℱ|^k` | `card_pow_mul_choose_le` (`ℕ`), `card_pow_mul_choose_le_real` |
| Theorem B (FFK 5.1), `1 ≤ l ≤ k ≤ r`: `|ℱ|^l C(r,l)^k ≤ C(r,k)^l |∂^{k−l}ℱ|^k` | `card_pow_mul_choose_le_iterate` |
| `ℱ_A`, the members with colour set `A` | `ℱ.filter (·.image c = A)` |
| `f_B`, the members of `∂ℱ` with colour set `B` | `colourCount c (∂ ℱ) B` |
| `π_j F` | `colourErase c j F` (`Shadows/LoomisWhitney.lean`) |
| `u(B) = f_B^{1/(k−1)}` | the weight fed to `cliqueSum_pow_le` (`Shadows/WeightedMaclaurin.lean`) |

Proof of Theorem A (`card_pow_mul_choose_le_real`):

1. `|ℱ| = ∑_{|A| = k} |ℱ_A|` and `|∂ℱ| = ∑_{|B| = k−1} f_B`, since members of `ℱ` (of `∂ℱ`) are
   rainbow `k`-sets (`(k−1)`-sets, `IsRainbowFamily.shadow`) and their colour sets have that size.
2. Loomis–Whitney (`loomisWhitney_of_two_le`): `|ℱ_A|^{k−1} ≤ ∏_{j ∈ A} |π_j ℱ_A|`; for a rainbow
   `F` with colour set `A` and `j = c x ∈ A`, `π_j F = F ∖ {x}` (`colourErase_eq_erase`) has colour
   set `A ∖ {j}` (`image_colourErase`), so `π_j ℱ_A ⊆ {G ∈ ∂ℱ | colour set A ∖ {j}}`
   (`image_colourErase_subset`) and `|ℱ_A|^{k−1} ≤ ∏_{B ⊂ A, |B| = k−1} f_B`, the reindexing
   `j ↦ A ∖ {j}` being `prod_powersetCard_card_sub_one`.
3. With `u = f^{1/(k−1)}` this reads `|ℱ_A| ≤ ∏_B u(B)`, so `|ℱ| ≤ cliqueSum univ k u`, while
   `powerSum univ k u = ∑_B f_B = |∂ℱ|`; `cliqueSum_pow_le` finishes.

Theorem B by iteration: with `D_j = |∂^[j] ℱ|` and `y_j = D_j / C(r, k−j)`, Theorem A on the
rainbow `(k−j)`-family `∂^[j] ℱ` reads `y_j^{m−1} ≤ y_{j+1}^m` (`m = k − j ≥ 2`), and induction on
`j` gives `y_0^{k−j} ≤ y_j^k` for `j ≤ k − 1` (`iterate_aux`): from `y_0^m ≤ y_j^k`,
`(y_0^{m−1})^m = (y_0^m)^{m−1} ≤ (y_j^{m−1})^k ≤ (y_{j+1}^k)^m`, and take `m`-th roots. At
`j = k − l` this is the theorem after clearing denominators. Only natural powers appear here; the
note's `x_j = y_j^{1/(k−j)}` is not needed.
-/
import ExteriorConvex.Shadows.WeightedMaclaurin
import ExteriorConvex.Shadows.LoomisWhitney

namespace ExteriorConvex
namespace Shadows

open Finset
open scoped FinsetFamily

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

/-! ### Rainbow families -/

/-- `ℱ` is a rainbow `k`-family: every member has `k` elements, of pairwise different colours. -/
def IsRainbowFamily (c : α → κ) (k : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ∀ F ∈ ℱ, Set.InjOn c F ∧ F.card = k

omit [DecidableEq κ] in
/-- The shadow of a rainbow `k`-family is a rainbow `(k−1)`-family. -/
theorem IsRainbowFamily.shadow {c : α → κ} {k : ℕ} {ℱ : Finset (Finset α)}
    (h : IsRainbowFamily c k ℱ) : IsRainbowFamily c (k - 1) (∂ ℱ) := by
  intro G hG
  obtain ⟨F, hF, x, hx, rfl⟩ := mem_shadow_iff.1 hG
  exact ⟨(h F hF).1.mono (coe_subset.2 (erase_subset x F)),
    by rw [card_erase_of_mem hx, (h F hF).2]⟩

omit [DecidableEq κ] in
/-- The `j`-fold shadow of a rainbow `k`-family is a rainbow `(k−j)`-family. -/
theorem IsRainbowFamily.iterate_shadow {c : α → κ} {k : ℕ} {ℱ : Finset (Finset α)}
    (h : IsRainbowFamily c k ℱ) (j : ℕ) : IsRainbowFamily c (k - j) (∂^[j] ℱ) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', show k - (j + 1) = k - j - 1 by omega]
    exact ih.shadow

/-- For a rainbow `F` and `x ∈ F`, deleting the colour of `x` deletes exactly `x`. -/
theorem colourErase_eq_erase {c : α → κ} {F : Finset α} (hF : Set.InjOn c F) {x : α}
    (hx : x ∈ F) : colourErase c (c x) F = F.erase x := by
  ext y
  simp only [colourErase, mem_filter, mem_erase]
  constructor
  · rintro ⟨hy, hcy⟩
    exact ⟨fun hyx => hcy (hyx ▸ rfl), hy⟩
  · rintro ⟨hyx, hy⟩
    exact ⟨hy, fun hc => hyx (hF hy hx hc)⟩

omit [DecidableEq α] in
/-- The colour set of `π_j F` is the colour set of `F` minus `j`. -/
theorem image_colourErase (c : α → κ) (j : κ) (F : Finset α) :
    (colourErase c j F).image c = (F.image c).erase j := by
  rw [colourErase, ← filter_ne', filter_image]

/-- `f_B`: the number of members of `𝒢` with colour set `B`. -/
def colourCount (c : α → κ) (𝒢 : Finset (Finset α)) (B : Finset κ) : ℕ :=
  (𝒢.filter fun G => G.image c = B).card

/-- Step 2, the inclusion: for `ℱ` rainbow and `j ∈ A`, `π_j ℱ_A` consists of members of `∂ℱ` with
colour set `A ∖ {j}`. -/
theorem image_colourErase_subset {c : α → κ} {k : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsRainbowFamily c k ℱ) {A : Finset κ} {j : κ} (hj : j ∈ A) :
    (ℱ.filter fun F => F.image c = A).image (colourErase c j) ⊆
      (∂ ℱ).filter fun G => G.image c = A.erase j := by
  intro G hG
  obtain ⟨F, hF, rfl⟩ := mem_image.1 hG
  obtain ⟨hFℱ, hFA⟩ := mem_filter.1 hF
  rw [← hFA] at hj
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
  refine mem_filter.2 ⟨mem_shadow_iff.2 ⟨F, hFℱ, x, hx, ?_⟩, ?_⟩
  · exact (colourErase_eq_erase (hℱ F hFℱ).1 hx).symm
  · rw [image_colourErase, hFA]

/-- Reindexing the `(|A|−1)`-subsets of a nonempty `A` by the deleted element. -/
theorem prod_powersetCard_card_sub_one {M : Type*} [CommMonoid M] {A : Finset κ}
    (hA : A.Nonempty) (g : Finset κ → M) :
    ∏ B ∈ A.powersetCard (A.card - 1), g B = ∏ j ∈ A, g (A.erase j) := by
  symm
  refine prod_nbij (fun j => A.erase j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact mem_powersetCard.2 ⟨erase_subset j A, card_erase_of_mem hj⟩
  · intro i hi j _ hij
    exact (erase_inj A hi).1 hij
  · intro B hB
    obtain ⟨hBA, hBc⟩ := mem_powersetCard.1 (mem_coe.1 hB)
    have hc : (A \ B).card = 1 := by
      rw [card_sdiff_of_subset hBA, hBc]
      have := hA.card_pos
      omega
    obtain ⟨j, hj⟩ := card_eq_one.1 hc
    have hjA : j ∈ A := (mem_sdiff.1 (hj ▸ mem_singleton_self j)).1
    have hjB : j ∉ B := (mem_sdiff.1 (hj ▸ mem_singleton_self j)).2
    refine ⟨j, mem_coe.2 hjA, ?_⟩
    ext x
    simp only [mem_erase]
    constructor
    · rintro ⟨hxj, hxA⟩
      by_contra hxB
      have : x ∈ A \ B := mem_sdiff.2 ⟨hxA, hxB⟩
      rw [hj, mem_singleton] at this
      exact hxj this
    · intro hxB
      exact ⟨fun h => hjB (h ▸ hxB), hBA hxB⟩

/-! ### Theorem A: one step -/

/-- **Theorem A**, real form: for `2 ≤ k ≤ r` and a rainbow `k`-family `ℱ`,
`|ℱ|^{k−1} C(r,k−1)^k ≤ C(r,k)^{k−1} |∂ℱ|^k`. -/
theorem card_pow_mul_choose_le_real [Fintype κ] (c : α → κ) {k : ℕ} (hk : 2 ≤ k)
    (hkr : k ≤ Fintype.card κ) {ℱ : Finset (Finset α)} (hℱ : IsRainbowFamily c k ℱ) :
    (ℱ.card : ℝ) ^ (k - 1) * ((Fintype.card κ).choose (k - 1) : ℝ) ^ k ≤
      ((Fintype.card κ).choose k : ℝ) ^ (k - 1) * ((∂ ℱ).card : ℝ) ^ k := by
  have hk1 : k - 1 ≠ 0 := by omega
  set u : Finset κ → ℝ := fun B => (colourCount c (∂ ℱ) B : ℝ) ^ ((k - 1 : ℕ) : ℝ)⁻¹ with hu
  have hu0 : ∀ B, 0 ≤ u B := fun B => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hupow : ∀ B, u B ^ (k - 1) = (colourCount c (∂ ℱ) B : ℝ) := fun B =>
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hk1
  -- Steps 1–3 for `ℱ`: `|ℱ| ≤ K(u)`
  have h1 : (ℱ.card : ℝ) ≤ cliqueSum univ k u := by
    have hsplit : ℱ.card = ∑ A ∈ (univ : Finset κ).powersetCard k,
        (ℱ.filter fun F => F.image c = A).card :=
      card_eq_sum_card_fiberwise fun F hF => mem_powersetCard.2
        ⟨subset_univ _, by rw [card_image_of_injOn (hℱ F hF).1, (hℱ F hF).2]⟩
    rw [hsplit, cliqueSum]
    push_cast
    refine sum_le_sum fun A hA => ?_
    have hAk := (mem_powersetCard.1 hA).2
    have hAne : A.Nonempty := card_pos.1 (by omega)
    have hLW := loomisWhitney_of_two_le c (A := A) (by omega) (ℱ.filter fun F => F.image c = A)
    have hle : (ℱ.filter fun F => F.image c = A).card ^ (k - 1) ≤
        ∏ B ∈ A.powersetCard (k - 1), colourCount c (∂ ℱ) B := by
      rw [← hAk, prod_powersetCard_card_sub_one hAne]
      refine hLW.trans (prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => ?_)
      exact card_le_card (image_colourErase_subset hℱ hj)
    have hle' : ((ℱ.filter fun F => F.image c = A).card : ℝ) ^ (k - 1) ≤
        (∏ B ∈ A.powersetCard (k - 1), u B) ^ (k - 1) := by
      rw [← prod_pow]
      simp_rw [hupow]
      exact_mod_cast hle
    exact (pow_le_pow_iff_left₀ (by positivity) (prod_nonneg fun _ _ => hu0 _) hk1).1 hle'
  -- `S(u) = |∂ℱ|`
  have h2 : powerSum univ k u = ((∂ ℱ).card : ℝ) := by
    rw [powerSum]
    simp_rw [hupow]
    have hsh := hℱ.shadow
    rw [card_eq_sum_card_fiberwise (f := fun G => G.image c)
      (t := (univ : Finset κ).powersetCard (k - 1)) fun G hG => mem_powersetCard.2
        ⟨subset_univ _, by rw [card_image_of_injOn (hsh G hG).1, (hsh G hG).2]⟩]
    push_cast
    rfl
  have h3 := cliqueSum_pow_le (univ : Finset κ) k hk (by rwa [card_univ]) u hu0
  rw [card_univ, h2] at h3
  refine le_trans ?_ h3
  gcongr

/-- **Theorem A** (one-step shadow bound for rainbow families): for `2 ≤ k ≤ r` and a rainbow
`k`-family `ℱ`, `|ℱ|^{k−1} · C(r, k−1)^k ≤ C(r, k)^{k−1} · |∂ℱ|^k`. -/
theorem card_pow_mul_choose_le [Fintype κ] (c : α → κ) {k : ℕ} (hk : 2 ≤ k)
    (hkr : k ≤ Fintype.card κ) {ℱ : Finset (Finset α)} (hℱ : IsRainbowFamily c k ℱ) :
    ℱ.card ^ (k - 1) * (Fintype.card κ).choose (k - 1) ^ k ≤
      (Fintype.card κ).choose k ^ (k - 1) * (∂ ℱ).card ^ k := by
  have h := card_pow_mul_choose_le_real c hk hkr hℱ
  exact_mod_cast h

/-! ### Theorem B: all levels -/

/-- The induction behind Theorem B: with `y_j = |∂^[j] ℱ| / C(r, k−j)`, `y_0^{k−j} ≤ y_j^k` for
`j ≤ k − 1`. -/
theorem iterate_aux [Fintype κ] (c : α → κ) {k : ℕ} (hkr : k ≤ Fintype.card κ)
    {ℱ : Finset (Finset α)} (hℱ : IsRainbowFamily c k ℱ) :
    ∀ j, j + 1 ≤ k →
      ((ℱ.card : ℝ) / ((Fintype.card κ).choose k : ℝ)) ^ (k - j) ≤
        (((∂^[j] ℱ).card : ℝ) / ((Fintype.card κ).choose (k - j) : ℝ)) ^ k := by
  set r := Fintype.card κ with hr
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have ih := ih (by omega)
    set m := k - j with hm
    have hm2 : 2 ≤ m := by omega
    have hmr : m ≤ r := by omega
    have hA := card_pow_mul_choose_le_real c hm2 hmr (hℱ.iterate_shadow j)
    rw [← Function.iterate_succ_apply' Finset.shadow j ℱ] at hA
    rw [show k - (j + 1) = m - 1 by omega]
    set y0 : ℝ := (ℱ.card : ℝ) / (r.choose k : ℝ) with hy0
    set yj : ℝ := ((∂^[j] ℱ).card : ℝ) / (r.choose m : ℝ) with hyj
    set yj1 : ℝ := ((∂^[j + 1] ℱ).card : ℝ) / (r.choose (m - 1) : ℝ) with hyj1
    have hcm : (0 : ℝ) < (r.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmr
    have hcm1 : (0 : ℝ) < (r.choose (m - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hy0n : 0 ≤ y0 := by positivity
    have hyjn : 0 ≤ yj := by positivity
    have hyj1n : 0 ≤ yj1 := by positivity
    -- Theorem A at level `j`: `y_j^{m−1} ≤ y_{j+1}^m`
    have hstep : yj ^ (m - 1) ≤ yj1 ^ m := by
      rw [hyj, hyj1, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hm0 : m ≠ 0 := by omega
    refine (pow_le_pow_iff_left₀ (pow_nonneg hy0n _) (pow_nonneg hyj1n _) hm0).1 ?_
    calc (y0 ^ (m - 1)) ^ m = (y0 ^ m) ^ (m - 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (yj ^ k) ^ (m - 1) := pow_le_pow_left₀ (pow_nonneg hy0n _) ih _
      _ = (yj ^ (m - 1)) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (yj1 ^ m) ^ k := pow_le_pow_left₀ (pow_nonneg hyjn _) hstep _
      _ = (yj1 ^ k) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]

/-- **Theorem B** (Frankl–Füredi–Kalai 1988, Theorem 5.1): for `1 ≤ l ≤ k ≤ r` and a rainbow
`k`-family `ℱ`, `|ℱ|^l · C(r, l)^k ≤ C(r, k)^l · |∂^{k−l} ℱ|^k`. Normalised: if
`|ℱ| = C(r, k) xᵏ` then `|∂^{k−l} ℱ| ≥ C(r, l) xˡ`. -/
theorem card_pow_mul_choose_le_iterate [Fintype κ] (c : α → κ) {k l : ℕ} (hl : 1 ≤ l)
    (hlk : l ≤ k) (hkr : k ≤ Fintype.card κ) {ℱ : Finset (Finset α)}
    (hℱ : IsRainbowFamily c k ℱ) :
    ℱ.card ^ l * (Fintype.card κ).choose l ^ k ≤
      (Fintype.card κ).choose k ^ l * (∂^[k - l] ℱ).card ^ k := by
  have h := iterate_aux c hkr hℱ (k - l) (by omega)
  rw [show k - (k - l) = l by omega, div_pow, div_pow,
    div_le_div_iff₀ (pow_pos (by exact_mod_cast Nat.choose_pos hkr) _)
      (pow_pos (by exact_mod_cast Nat.choose_pos (hlk.trans hkr)) _)] at h
  have h' : (ℱ.card : ℝ) ^ l * ((Fintype.card κ).choose l : ℝ) ^ k ≤
      ((Fintype.card κ).choose k : ℝ) ^ l * ((∂^[k - l] ℱ).card : ℝ) ^ k := by
    linarith
  exact_mod_cast h'

end Shadows
end ExteriorConvex
