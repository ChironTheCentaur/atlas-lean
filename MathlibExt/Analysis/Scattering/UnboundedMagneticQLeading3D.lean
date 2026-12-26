/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

/-!
# Unbounded magnetic stability, q step Q3c: the leading magnetic term on every frame

PAPER_STEP Step 6 (revised): the term `2iτ ∫_B (U(e₁+ie₂)·H̃) f₁ f₂` of the q identity
(`habQ_identity`) is bounded on EVERY frame, with no goodness at the curl scale:

* `norm_rotFrameZ_le`: `|(U(e₁ + i e₂))ⱼ| ≤ 2`;
* `norm_integral_jDot_mul_le`: `|∫_B jDot U H · f| ≤ 2 K_f ∑ⱼ ∫_B |Hⱼ|` for `|f| ≤ K_f`;
* `lintegral_norm_le_sqrt_vol`: `∫_B |h| ≤ |B|^{1/2} ‖h‖_{L²(B)}`, so the term is `≤ C τ ‖H̃‖₂`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQLeading3D

open MeasureTheory Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem norm_rotFrameZ_le (U : Rot) (j : Fin 3) : ‖rotFrameZ U j‖ ≤ 2 := by
  have h : ∀ i : Fin 3, ‖(rotU U (bv i) j : ℂ)‖ ≤ 1 := fun i => by
    rw [Complex.norm_real]
    calc ‖rotU U (bv i) j‖ ≤ ‖rotU U (bv i)‖ := PiLp.norm_apply_le _ j
      _ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_bv]
  calc ‖rotFrameZ U j‖ ≤ ‖(rotU U (bv 0) j : ℂ)‖ + ‖Complex.I * (rotU U (bv 1) j : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ 1 + 1 := by
        rw [norm_mul, Complex.norm_I, one_mul]; exact add_le_add (h 0) (h 1)
    _ = 2 := by norm_num

theorem norm_jDot_le (U : Rot) (H : Fin 3 → R3 → ℂ) (x : R3) :
    ‖jDot U H x‖ ≤ 2 * ∑ j, ‖H j x‖ := by
  rw [jDot, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_rotFrameZ_le U j) (norm_nonneg _)

/-- **Q3c, L¹ form**: `|∫_B jDot U H · f| ≤ 2 K_f ∑ⱼ ∫_B |Hⱼ|`. -/
theorem norm_integral_jDot_mul_le (U : Rot) {H : Fin 3 → R3 → ℂ}
    (hH : ∀ j, Integrable (H j) μB) {f : R3 → ℂ} {Kf : ℝ} (hf : ∀ x, ‖f x‖ ≤ Kf) :
    ‖∫ x, jDot U H x * f x ∂μB‖ ≤ 2 * Kf * ∑ j, ∫ x, ‖H j x‖ ∂μB := by
  have hKf : 0 ≤ Kf := (norm_nonneg _).trans (hf 0)
  have hi : Integrable (fun x => 2 * Kf * ∑ j, ‖H j x‖) μB :=
    (integrable_finsetSum _ fun j _ => (hH j).norm).const_mul _
  calc ‖∫ x, jDot U H x * f x ∂μB‖ ≤ ∫ x, 2 * Kf * ∑ j, ‖H j x‖ ∂μB := by
        refine norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun x => ?_)
        rw [norm_mul]
        calc ‖jDot U H x‖ * ‖f x‖ ≤ (2 * ∑ j, ‖H j x‖) * Kf :=
              mul_le_mul (norm_jDot_le U H x) (hf x) (norm_nonneg _) (by positivity)
          _ = 2 * Kf * ∑ j, ‖H j x‖ := by ring
    _ = 2 * Kf * ∑ j, ∫ x, ‖H j x‖ ∂μB := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => (hH j).norm]

/-- `∫_B |h| ≤ |B|^{1/2} ‖h‖_{L²(B)}` (Cauchy–Schwarz on the unit ball). -/
theorem eLpNorm_one_le_sqrt_vol {h : R3 → ℂ} (hm : AEStronglyMeasurable h μB) :
    eLpNorm h 1 μB ≤ eLpNorm h 2 μB * μB Set.univ ^ (1 / 2 : ℝ) := by
  have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μB) (p := 1) (q := 2)
    (by norm_num) hm
  have e : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rwa [e] at this

end MathlibExt.Analysis.Scattering.UnboundedMagneticQLeading3D
