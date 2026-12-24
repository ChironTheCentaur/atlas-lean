/-
Copyright (c) 2026 atlas-lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Analysis.Scattering.HabermanThm53Assembly3D

/-!
# Haberman Theorem 5.3 with a `τ`-dependent rotation part → `HabermanGoodFrames` (AH81, Q4)

`HabThm53` (`HabermanThm53Assembly3D.lean`) asks for a rotation part `A_k(U)` that does not depend
on `τ` inside the dyadic block `[2^k, 2^{k+1}]`. The operators of Lemma 4.2 depend on `τ` through
their scales `λ = τ/2^{k'}`, `ν = τ/(8·2^m)`, so the natural `A` (`habA`,
`HabermanLemma51HabT3D.lean`) is a function of `(τ, U)`. This file gives the variant in which
(23) is the **`τ`-averaged** condition

  `∑_k (k+1)⁻¹ · 2^{-k} ∫_{2^k}^{2^{k+1}} ∫ A_k(τ, U)^p dρ(U) dτ < ∞`,

and proves it implies `HabAvgSmall`, hence `HabermanGoodFrames`, by the same Markov argument as
`habAvgSmall_of_thm53` (now applied inside the `τ`-integral).

* `HabThm53T`, `habAvgSmall_of_thm53T`, `habermanGoodFrames_of_thm53T`, `habThm53T_zero`.
* `habThm53T_of_thm53`: the original form is a special case (`A k τ U := A k U`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **Haberman's Theorem 5.3, (21)–(23), with `A_k` depending on `(τ, U)`**: as `HabThm53`, but
the rotation part is `A k τ U`, jointly measurable, and (23) is averaged over the block in `τ`. -/
def HabThm53T (a₁ a₂ : R3 → R3) : Prop :=
  ∀ F : HabFrame, ∃ (P : ℝ → Rot → ℝ≥0∞) (C : ℕ → ℝ≥0∞) (A : ℕ → ℝ → Rot → ℝ≥0∞) (p : ℝ),
    0 < p ∧ (∀ τ, Measurable (P τ)) ∧ (∀ k, Measurable (Function.uncurry (A k))) ∧
    (∀ (k : ℕ) (τ : ℝ), τ ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k) → ∀ U,
      habRatioSum τ (F.map (rotU U)) a₁ a₂ ≤ P τ U + C k + A k τ U) ∧
    Tendsto (fun k : ℕ => (ENNReal.ofReal (2 ^ k))⁻¹ *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, P τ U ∂rotRho) atTop (𝓝 0) ∧
    Tendsto C atTop (𝓝 0) ∧
    ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * ((ENNReal.ofReal (2 ^ k))⁻¹ *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, A k τ U ^ p ∂rotRho) ≠ ⊤

theorem habAvgSmall_of_thm53T {a₁ a₂ : R3 → R3} (h : HabThm53T a₁ a₂) :
    HabAvgSmall a₁ a₂ := by
  intro F ε hε δ hδ M₀
  obtain ⟨P, C, A, p, hp, hPm, hAm, hsplit, hP, hC, hA⟩ := h F
  set c : ℝ≥0∞ := ENNReal.ofReal (ε ^ 2)
  have hc0 : c ≠ 0 := by simp [c, hε.ne']
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set c3 : ℝ≥0∞ := c / 3
  have hc30 : c3 ≠ 0 := by simp [c3, hc0]
  have hc3t : c3 ≠ ⊤ := ENNReal.div_ne_top hct (by norm_num)
  have hc3p0 : c3 ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc30) hc3t).ne'
  have hc3pt : c3 ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le hc3t
  have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ.ne').ne'
  have e1 : ∀ᶠ k : ℕ in atTop, (ENNReal.ofReal (2 ^ k))⁻¹ *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, P τ U ∂rotRho < δ / 2 * c3 :=
    (tendsto_order.1 hP).2 _ (pos_iff_ne_zero.2 (mul_ne_zero hδ2 hc30))
  have e2 : ∀ᶠ k : ℕ in atTop, C k < c3 := (tendsto_order.1 hC).2 _ (pos_iff_ne_zero.2 hc30)
  have e3 : ∀ᶠ k : ℕ in atTop, M₀ ≤ (2 : ℝ) ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop M₀
  have f4 : ∃ᶠ k : ℕ in atTop, (ENNReal.ofReal (2 ^ k))⁻¹ *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, A k τ U ^ p ∂rotRho < δ / 2 * c3 ^ p :=
    frequently_lt_of_tsum_inv_ne_top hA (pos_iff_ne_zero.2 (mul_ne_zero hδ2 hc3p0))
  obtain ⟨k, hk4, hk1, hk2, hk3⟩ := (f4.and_eventually (e1.and (e2.and e3))).exists
  set M : ℝ := 2 ^ k
  have hMpos : 0 < M := by positivity
  refine ⟨M, hk3, hMpos, ?_⟩
  have hAτ : ∀ τ, Measurable (A k τ) := fun τ =>
    (hAm k).comp (measurable_const.prodMk measurable_id)
  have hY : Measurable fun τ => (∫⁻ U, A k τ U ^ p ∂rotRho) / c3 ^ p :=
    (((hAm k).pow_const p).lintegral_prod_right').div_const _
  -- pointwise in `τ`: Markov on `P τ` and on `A k τ ^ p`
  have hpt : ∀ τ ∈ Icc M (2 * M), rotRho (habBadSet τ F a₁ a₂ ε) ≤
      (∫⁻ U, P τ U ∂rotRho) / c3 + (∫⁻ U, A k τ U ^ p ∂rotRho) / c3 ^ p := by
    intro τ hτ
    have hsub : habBadSet τ F a₁ a₂ ε ⊆ {U | c3 ≤ P τ U} ∪ {U | c3 ^ p ≤ A k τ U ^ p} := by
      intro U hU
      by_contra hno
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hno
      have hA' : A k τ U < c3 := by
        by_contra hle
        exact (not_le.2 hno.2) (ENNReal.rpow_le_rpow (not_lt.1 hle) hp.le)
      have hlt : habRatioSum τ (F.map (rotU U)) a₁ a₂ < c := by
        calc _ ≤ P τ U + C k + A k τ U := hsplit k τ hτ U
          _ < c3 + c3 + c3 := ENNReal.add_lt_add (ENNReal.add_lt_add hno.1 hk2) hA'
          _ = c := ENNReal.add_thirds c
      exact (not_le.2 hlt) (habBadSet_subset hε hU)
    calc rotRho (habBadSet τ F a₁ a₂ ε)
        ≤ rotRho ({U | c3 ≤ P τ U} ∪ {U | c3 ^ p ≤ A k τ U ^ p}) := measure_mono hsub
      _ ≤ rotRho {U | c3 ≤ P τ U} + rotRho {U | c3 ^ p ≤ A k τ U ^ p} := measure_union_le _ _
      _ ≤ _ := add_le_add (meas_ge_le_lintegral_div (hPm τ).aemeasurable hc30 hc3t)
          (meas_ge_le_lintegral_div ((hAτ τ).pow_const p).aemeasurable hc3p0 hc3pt)
  calc (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), rotRho (habBadSet τ F a₁ a₂ ε)
      ≤ (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M),
          ((∫⁻ U, P τ U ∂rotRho) / c3 + (∫⁻ U, A k τ U ^ p ∂rotRho) / c3 ^ p) :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc hpt)
    _ = (ENNReal.ofReal M)⁻¹ * (∫⁻ τ in Icc M (2 * M), ∫⁻ U, P τ U ∂rotRho) / c3 +
          (ENNReal.ofReal M)⁻¹ * (∫⁻ τ in Icc M (2 * M), ∫⁻ U, A k τ U ^ p ∂rotRho) /
            c3 ^ p := by
        rw [lintegral_add_right _ hY]
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc30),
          lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc3p0), mul_add, ← mul_assoc,
          ← mul_assoc]
    _ ≤ δ / 2 + δ / 2 := add_le_add (ENNReal.div_le_of_le_mul hk1.le)
        (ENNReal.div_le_of_le_mul hk4.le)
    _ = δ := ENNReal.add_halves δ

/-- **Theorem 5.3 (averaged form, `τ`-dependent `A`) ⇒ `HabermanGoodFrames`.** -/
theorem habermanGoodFrames_of_thm53T {a₁ a₂ : R3 → R3} (h : HabThm53T a₁ a₂) :
    HabermanGoodFrames a₁ a₂ :=
  habermanGoodFrames_of_avgSmall (habAvgSmall_of_thm53T h)

/-- The `τ`-independent form is a special case. -/
theorem habThm53T_of_thm53 {a₁ a₂ : R3 → R3} (h : HabThm53 a₁ a₂) : HabThm53T a₁ a₂ := by
  intro F
  obtain ⟨P, C, A, p, hp, hPm, hAm, hsplit, hP, hC, hA⟩ := h F
  refine ⟨P, C, fun k _ U => A k U, p, hp, hPm, fun k => (hAm k).comp measurable_snd,
    hsplit, hP, hC, ?_⟩
  refine ne_top_of_le_ne_top hA (le_of_eq (tsum_congr fun k => ?_))
  congr 1
  rw [setLIntegral_const, Real.volume_Icc, show 2 * 2 ^ k - (2 : ℝ) ^ k = 2 ^ k by ring,
    mul_comm, mul_assoc, ENNReal.mul_inv_cancel (by simp) ENNReal.ofReal_ne_top,
    mul_one]

/-- Non-vacuity: `HabThm53T 0 0` holds. -/
theorem habThm53T_zero : HabThm53T 0 0 := habThm53T_of_thm53 habThm53_zero

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
