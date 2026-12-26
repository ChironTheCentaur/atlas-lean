/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemmaH1Phase3D

/-!
# Lemma h1 on a ball of radius `R ≥ 1` (by scaling)

For `g ∈ C_c^∞(ℝ³)` vanishing off the unit ball and `R ≥ 1` (`lemma_h1_ball`),

`∫_{O(3)} ∫_{|x| ≤ R} |∂ⱼ Φ_U g|² dx dρ(U) ≤ ∫ h1Bound(R |ξ|) |𝓕 g(ξ)|² dξ`.

Route: `g_R(y) = g(R y)` again vanishes off the unit ball; `Φ_U g_R(y) = R⁻¹ Φ_U g(R y)`
(`cauchyPhase_dil`), so `∂ⱼ Φ_U g_R(y) = (∂ⱼ Φ_U g)(R y)` (`pd_cauchyPhase_dil`);
`𝓕 g_R(ξ) = R^{-3} 𝓕 g(ξ/R)` (`fourier_dil`); then `lemma_h1` for `g_R` and two changes of variables.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Complex FourierTransform
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.HabermanLemmaH1

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Fourier transform of a dilate: `𝓕 (g(R ·))(ξ) = R^{-3} 𝓕 g(ξ / R)`. -/
theorem fourier_dil {R : ℝ} (hR : 0 < R) (g : R3 → ℂ) (ξ : R3) :
    𝓕 (fun y => g (R • y)) ξ = ((R ^ 3)⁻¹ : ℝ) • 𝓕 g (R⁻¹ • ξ) := by
  rw [fourier_eq_phase, fourier_eq_phase]
  have h := integral_comp_smul_three hR (fun v => phase (-inner ℝ v (R⁻¹ • ξ)) * g v)
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [real_inner_smul_left, real_inner_smul_right]
  congr 3
  field_simp

/-- The Cauchy phase of a dilate: `Φ (g(R ·))(y) = R⁻¹ Φ g(R y)`. -/
theorem cauchyPhase_dil (ζ0 : Fin 3 → ℂ) {R : ℝ} (hR : 0 < R) (g : R3 → ℂ) (y : R3) :
    cauchyPhase ζ0 (fun z => g (R • z)) y = (R : ℂ)⁻¹ * cauchyPhase ζ0 g (R • y) := by
  simp only [cauchyPhase]
  set G : ℂ → ℂ := fun w => g (R • y - planeMap ζ0 w) / w
  have h := Measure.integral_comp_smul (μ := (volume : Measure ℂ)) G R
  rw [Complex.finrank_real_complex, abs_of_pos (by positivity)] at h
  have hpt : ∀ w : ℂ, g (R • (y - planeMap ζ0 w)) / w = (R : ℂ) * G (R • w) := by
    intro w
    have hl : planeL ζ0 (R • w) = R • planeL ζ0 w := (planeL ζ0).map_smul R w
    simp only [G, planeMap, hl, smul_sub]
    rw [Complex.real_smul]
    have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    by_cases hw : w = 0
    · simp [hw]
    · field_simp
  simp_rw [hpt]
  rw [integral_const_mul, h, Complex.real_smul]
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  push_cast
  field_simp

open scoped ContDiff in
/-- `∂ⱼ Φ(g(R·))(y) = (∂ⱼ Φ g)(R y)`. -/
theorem pd_cauchyPhase_dil {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {g : R3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {R : ℝ} (hR : 0 < R) (j : Fin 3) (y : R3) :
    pd j (cauchyPhase ζ0 (fun z => g (R • z))) y = pd j (cauchyPhase ζ0 g) (R • y) := by
  have hΦ : Differentiable ℝ (cauchyPhase ζ0 g) :=
    (contDiff_cauchyPhase hζ (hg.of_le (by exact_mod_cast le_top)) hgc).differentiable (by simp)
  have he : cauchyPhase ζ0 (fun z => g (R • z)) =
      fun z => (R : ℂ)⁻¹ * cauchyPhase ζ0 g (R • z) := funext (cauchyPhase_dil ζ0 hR g)
  have hd : HasFDerivAt (fun z : R3 => (R : ℂ)⁻¹ * cauchyPhase ζ0 g (R • z))
      ((R : ℂ)⁻¹ • ((fderiv ℝ (cauchyPhase ζ0 g) (R • y)).comp (R • ContinuousLinearMap.id ℝ R3)))
      y := by
    have h1 : HasFDerivAt (fun z : R3 => R • z) (R • ContinuousLinearMap.id ℝ R3) y :=
      (hasFDerivAt_id y).const_smul R
    exact ((hΦ (R • y)).hasFDerivAt.comp y h1).const_mul _
  rw [pd, he, hd.fderiv, pd]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [Complex.real_smul]
  field_simp

open scoped ContDiff in
/-- **Lemma h1 on the ball of radius `R ≥ 1`.** For `g ∈ C_c^∞` vanishing off the unit ball,
`∫_{O(3)} ∫_{|x| ≤ R} |∂ⱼ Φ_U g|² dx dρ(U) ≤ ∫ h1Bound(R |ξ|) |𝓕 g(ξ)|² dξ`. -/
theorem lemma_h1_ball {g : R3 → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : ∀ y, 1 < ‖y‖ → g y = 0) (j : Fin 3) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) R,
        ‖pd j (cauchyPhase (rotFrameZ U) g) x‖ₑ ^ 2) ∂rotRho ≤
      ∫⁻ ξ, ENNReal.ofReal (h1Bound (R * ‖ξ‖)) * ‖𝓕 g ξ‖ₑ ^ 2 := by
  have hR0 : 0 < R := by linarith
  set gR : R3 → ℂ := fun z => g (R • z)
  have hgR : ContDiff ℝ ∞ gR := hg.comp (contDiff_const_smul R)
  have hgRc : HasCompactSupport gR := hgc.comp_smul hR0.ne'
  have hgRs : ∀ y, 1 < ‖y‖ → gR y = 0 := fun y hy => by
    apply hgs
    rw [norm_smul, Real.norm_of_nonneg hR0.le]
    nlinarith
  have h1 := lemma_h1 hgR hgRc hgRs j
  set c : ℝ≥0∞ := ENNReal.ofReal (R ^ 3)⁻¹
  have hc0 : c ≠ 0 := by simp [c]; positivity
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  -- the left side
  have hL : ∀ U : Rot, ∫⁻ x in Metric.closedBall (0 : R3) 1,
      ‖pd j (cauchyPhase (rotFrameZ U) gR) x‖ₑ ^ 2 =
      c * ∫⁻ x in Metric.closedBall (0 : R3) R, ‖pd j (cauchyPhase (rotFrameZ U) g) x‖ₑ ^ 2 := by
    intro U
    set F : R3 → ℝ≥0∞ := (Metric.closedBall (0 : R3) R).indicator
      (fun x => ‖pd j (cauchyPhase (rotFrameZ U) g) x‖ₑ ^ 2)
    have hB : ∀ r : ℝ, MeasurableSet (Metric.closedBall (0 : R3) r) :=
      fun r => Metric.isClosed_closedBall.measurableSet
    rw [← lintegral_indicator (hB 1), ← lintegral_indicator (hB R)]
    rw [← lintegral_comp_smul_pos hR0 F]
    refine lintegral_congr fun x => ?_
    simp only [F]
    have hmem : x ∈ Metric.closedBall (0 : R3) 1 ↔ R • x ∈ Metric.closedBall (0 : R3) R := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR0.le]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    by_cases hx : x ∈ Metric.closedBall (0 : R3) 1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.1 hx),
        pd_cauchyPhase_dil (isUnitCR_rotFrameZ U) hg hgc hR0]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hmem.2 h))]
  -- the right side
  have hRt : ∫⁻ ξ, ENNReal.ofReal (h1Bound ‖ξ‖) * ‖𝓕 gR ξ‖ₑ ^ 2 =
      c * ∫⁻ ξ, ENNReal.ofReal (h1Bound (R * ‖ξ‖)) * ‖𝓕 g ξ‖ₑ ^ 2 := by
    set f : R3 → ℝ≥0∞ := fun η => ENNReal.ofReal (h1Bound (R * ‖η‖)) * ‖𝓕 g η‖ₑ ^ 2
    have hRi : 0 < R⁻¹ := inv_pos.2 hR0
    have hsub := lintegral_comp_smul_pos hRi f
    have hpt : ∀ ξ : R3, ENNReal.ofReal (h1Bound ‖ξ‖) * ‖𝓕 gR ξ‖ₑ ^ 2 =
        c ^ 2 * f (R⁻¹ • ξ) := by
      intro ξ
      have hn : R * ‖R⁻¹ • ξ‖ = ‖ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg hRi.le, ← mul_assoc, mul_inv_cancel₀ hR0.ne', one_mul]
      simp only [f, gR, hn]
      rw [fourier_dil hR0, eNorm_smul, mul_pow]
      have : ‖((R ^ 3)⁻¹ : ℝ)‖ₑ = c := by
        rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      rw [this]; ring
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ (by simp [hct]), hsub]
    have hcc : c ^ 2 * ENNReal.ofReal ((R⁻¹) ^ 3)⁻¹ = c := by
      simp only [c, inv_pow, inv_inv]
      rw [sq, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
    rw [← mul_assoc, hcc]
  have hLU : ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) 1,
      ‖pd j (cauchyPhase (rotFrameZ U) gR) x‖ₑ ^ 2) ∂rotRho =
      c * ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) R,
        ‖pd j (cauchyPhase (rotFrameZ U) g) x‖ₑ ^ 2) ∂rotRho := by
    simp_rw [hL]; rw [lintegral_const_mul' _ _ hct]
  rw [hLU, hRt] at h1
  exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 h1

end MathlibExt.Analysis.Scattering.HabermanLemmaH1
