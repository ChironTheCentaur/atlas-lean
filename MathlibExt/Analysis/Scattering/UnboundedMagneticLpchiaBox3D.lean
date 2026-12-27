/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-!
# `‖Δf‖²_{X^{-1/2}_ζ}` by box sums (rung A2-3d-1b of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_PLAN.md`. Theorem A is **possibly new**; this file is one
Fourier-side step of Haberman's Lemma lpchia (arXiv 1512.01580), not the theorem.

Integrating `weight_le_dyadic`: if `|G(ξ)| = |k|² |g(ξ)|` (`k = 2πξ`), then
`‖G‖²_{X̂^{-1/2}} ≤ 84 ∫ |k|²|g|² + 16 Σ_{i,j} 2^{-i-j} ∫_{box i j} (|k| ℓ)² |g|²`,
with `box i j = {|⟨e₁,k⟩| ≤ 2^i, |⟨e₂,k⟩| ≤ 2^j}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open scoped ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The frequency box `{ξ : |⟨e₁,2πξ⟩| ≤ 2^i, |⟨e₂,2πξ⟩| ≤ 2^j}`. -/
def boxSet (F : HabFrame) (q : ℕ × ℕ) : Set R3 :=
  {ξ | |inner ℝ F.e1 (freq ξ)| ≤ (2 : ℝ) ^ q.1 ∧ |inner ℝ F.e2 (freq ξ)| ≤ (2 : ℝ) ^ q.2}

theorem measurableSet_boxSet (F : HabFrame) (q : ℕ × ℕ) : MeasurableSet (boxSet F q) := by
  have hc : Continuous freq := by unfold freq; fun_prop
  have h1 : Continuous fun ξ => |inner ℝ F.e1 (freq ξ)| := by fun_prop
  have h2 : Continuous fun ξ => |inner ℝ F.e2 (freq ξ)| := by fun_prop
  exact (measurableSet_le h1.measurable measurable_const).inter
    (measurableSet_le h2.measurable measurable_const)

theorem continuous_ellE (F : HabFrame) : Continuous (ellE F) := by
  unfold ellE; fun_prop

/-- **Box form of `‖Δf‖²_{X^{-1/2}_ζ}`.** -/
theorem habXHat_neg_half_le_box {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {G g : R3 → ℂ}
    (hg : AEMeasurable g) (hG : ∀ ξ, ‖G ξ‖ = ‖freq ξ‖ ^ 2 * ‖g ξ‖) :
    habXHat τ F (-(1 / 2)) G ≤
      84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖g ξ‖ₑ ^ 2) +
        16 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∫⁻ ξ in boxSet F q, ENNReal.ofReal ((‖freq ξ‖ * ellE F (freq ξ)) ^ 2) * ‖g ξ‖ₑ ^ 2 := by
  have hc : Continuous freq := by unfold freq; fun_prop
  have hgm : AEMeasurable fun ξ => ‖g ξ‖ₑ ^ 2 := hg.eNorm.pow_const 2
  -- pointwise
  have hpt : ∀ ξ, (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (2 * (-(1 / 2) : ℝ)) * ‖G ξ‖ₑ ^ 2
      ≤ 84 * (ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖g ξ‖ₑ ^ 2) +
        16 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ((boxSet F q).indicator
          (fun ξ => ENNReal.ofReal ((‖freq ξ‖ * ellE F (freq ξ)) ^ 2) * ‖g ξ‖ₑ ^ 2) ξ) := by
    intro ξ
    set k := freq ξ
    have hp0 : 0 < ‖habSym τ F k‖ + τ := by positivity
    have hw := weight_le_dyadic hτ F k
    have e1 : (‖habSym τ F k‖ₑ + ENNReal.ofReal τ) ^ (2 * (-(1 / 2) : ℝ)) =
        (ENNReal.ofReal (‖habSym τ F k‖ + τ))⁻¹ := by
      rw [show (2 * (-(1 / 2)) : ℝ) = -1 by norm_num, ENNReal.rpow_neg_one,
        ENNReal.ofReal_add (norm_nonneg _) hτ.le, ofReal_norm]
    have e2 : ‖G ξ‖ₑ ^ 2 = ENNReal.ofReal (‖k‖ ^ 4) * ‖g ξ‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ofReal_norm, hG, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have e3 : (ENNReal.ofReal (‖habSym τ F k‖ + τ))⁻¹ * ENNReal.ofReal (‖k‖ ^ 4) =
        ENNReal.ofReal (‖k‖ ^ 4 / (‖habSym τ F k‖ + τ)) := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hp0,
        mul_comm]
    have e4 : ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ((boxSet F q).indicator
          (fun ξ => ENNReal.ofReal ((‖freq ξ‖ * ellE F (freq ξ)) ^ 2) * ‖g ξ‖ₑ ^ 2) ξ) =
        boxSum |inner ℝ F.e1 k| |inner ℝ F.e2 k| *
          (ENNReal.ofReal ((‖k‖ * ellE F k) ^ 2) * ‖g ξ‖ₑ ^ 2) := by
      rw [boxSum, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun q => ?_
      by_cases hq : ξ ∈ boxSet F q
      · rw [indicator_of_mem hq, indicator_of_mem (show q ∈ {q : ℕ × ℕ | |inner ℝ F.e1 k| ≤
          (2 : ℝ) ^ q.1 ∧ |inner ℝ F.e2 k| ≤ (2 : ℝ) ^ q.2} from hq)]
        simp [mul_assoc, k]
      · rw [indicator_of_notMem hq, indicator_of_notMem (show q ∉ {q : ℕ × ℕ | |inner ℝ F.e1 k| ≤
          (2 : ℝ) ^ q.1 ∧ |inner ℝ F.e2 k| ≤ (2 : ℝ) ^ q.2} from hq)]
        simp
    rw [e1, e2, e4, ← mul_assoc, e3]
    calc ENNReal.ofReal (‖k‖ ^ 4 / (‖habSym τ F k‖ + τ)) * ‖g ξ‖ₑ ^ 2
        ≤ (84 * ENNReal.ofReal (‖k‖ ^ 2) + 16 * ENNReal.ofReal ((‖k‖ * ellE F k) ^ 2) *
            boxSum |inner ℝ F.e1 k| |inner ℝ F.e2 k|) * ‖g ξ‖ₑ ^ 2 := by gcongr
      _ = _ := by ring
  refine (lintegral_mono hpt).trans ?_
  have hW : Measurable fun ξ : R3 => ENNReal.ofReal ((‖freq ξ‖ * ellE F (freq ξ)) ^ 2) :=
    ((hc.norm.mul ((continuous_ellE F).comp hc)).pow 2).measurable.ennreal_ofReal
  have hV : Measurable fun ξ : R3 => ENNReal.ofReal (‖freq ξ‖ ^ 2) :=
    (hc.norm.pow 2).measurable.ennreal_ofReal
  have hterm : ∀ q : ℕ × ℕ, AEMeasurable fun ξ => ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
      ((boxSet F q).indicator
        (fun ξ => ENNReal.ofReal ((‖freq ξ‖ * ellE F (freq ξ)) ^ 2) * ‖g ξ‖ₑ ^ 2) ξ) := fun q =>
    ((hW.aemeasurable.mul hgm).indicator (measurableSet_boxSet F q)).const_mul _
  have hA : AEMeasurable fun ξ => 84 * (ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖g ξ‖ₑ ^ 2) :=
    (hV.aemeasurable.mul hgm).const_mul _
  rw [lintegral_add_left' hA, lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num), lintegral_tsum hterm]
  refine le_of_eq (congrArg (fun t => _ + 16 * t) (tsum_congr fun q => ?_))
  rw [lintegral_const_mul' _ _ (by simp), lintegral_indicator (measurableSet_boxSet F q)]

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
