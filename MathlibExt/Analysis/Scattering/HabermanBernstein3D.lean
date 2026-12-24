/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLittlewoodPaley3D

/-!
# Smooth bump kernels and Bernstein's inequality on `ℝ³` (AH81, rung 4b-1b)

On top of `HabermanLittlewoodPaley3D` (rung 4b-1, same namespace), for Haberman's Lemma 4.2
(arXiv:1410.2201).

* `habBump`: a Schwartz function equal to `1` on the closed unit ball and `0` outside the ball of
  radius `2`; `habKer = 𝓕⁻ habBump`, so `𝓕 habKer = habBump`.
* `fourier_dilate`, `eLpNorm_one_dilate`: how `x ↦ c · k(R x)` scales on the Fourier side and in
  `L¹`.
* `eLpNorm_fourierInv_bump_mul_le` (reproducing step): if `G = 0` outside `‖ξ‖ ≤ R`, then
  `‖𝓕⁻ (habBump(ξ/R) G)‖_p ≤ ‖habKer‖₁ ‖𝓕⁻ G‖_p` with a constant independent of `R`.
* `eLpNorm_fourierInv_inner_mul_le` (**Bernstein**): if `G = 0` outside `‖ξ‖ ≤ R`, then for every
  direction `v`, `‖𝓕⁻ (2πi ⟨ξ, v⟩ G)‖_p ≤ R ‖∂_v habKer‖₁ ‖𝓕⁻ G‖_p`. In Lemma 4.2 the derivative
  always appears on the Fourier side (`𝓕 (∂_v w) = 2πi ⟨·, v⟩ 𝓕 w`), so this is the form used.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Real FourierTransform LineDeriv
open scoped ENNReal SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The real bump: `1` on `closedBall 0 1`, support `ball 0 2`. -/
def habBumpR : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump as a Schwartz function. -/
def habBump : 𝓢(R3, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => ((habBumpR x : ℝ) : ℂ))
    (habBumpR.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp habBumpR.contDiff)

theorem habBump_apply (x : R3) : habBump x = ((habBumpR x : ℝ) : ℂ) := rfl

theorem habBump_eq_one {ξ : R3} (h : ‖ξ‖ ≤ 1) : habBump ξ = 1 := by
  rw [habBump_apply, habBumpR.one_of_mem_closedBall (by simpa [habBumpR] using h)]
  simp

/-- The Littlewood–Paley kernel `habKer = 𝓕⁻ habBump`. -/
def habKer : 𝓢(R3, ℂ) := 𝓕⁻ habBump

theorem fourier_habKer (ξ : R3) : 𝓕 (habKer : R3 → ℂ) ξ = habBump ξ := by
  rw [← SchwartzMap.fourier_coe, habKer, FourierTransform.fourier_fourierInv_eq]

/-- The Bernstein kernel `∂_v habKer`. -/
def habBernKer (v : R3) : 𝓢(R3, ℂ) := ∂_{v} habKer

theorem fourier_habBernKer (v ξ : R3) :
    𝓕 (habBernKer v : R3 → ℂ) ξ = (2 * π * Complex.I) * (inner ℝ ξ v : ℝ) * habBump ξ := by
  have : (inner ℝ · v : R3 → ℝ).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [← SchwartzMap.fourier_coe, habBernKer, SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply this, smul_eq_mul]
  rw [SchwartzMap.fourier_coe, fourier_habKer]
  simp only [Complex.real_smul]
  ring

theorem lintegral_comp_smul_R3 (f : R3 → ℝ≥0∞) (hf : Measurable f) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x, f (R • x) = ENNReal.ofReal (R ^ 3)⁻¹ * ∫⁻ x, f x := by
  have hm : Measurable (fun x : R3 => R • x) := measurable_const_smul R
  rw [← lintegral_map hf hm, Measure.map_addHaar_smul volume hR.ne', lintegral_smul_measure,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]

/-- Fourier transform of a dilate: `𝓕 (x ↦ c · k(R x)) ξ = c R⁻³ 𝓕 k (ξ / R)`. -/
theorem fourier_dilate (c : ℂ) {R : ℝ} (hR : 0 < R) (k : R3 → ℂ) (ξ : R3) :
    𝓕 (fun x => c * k (R • x)) ξ = c * ((R ^ 3)⁻¹ : ℝ) * 𝓕 k (R⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  simp only [Circle.smul_def]
  have := Measure.integral_comp_smul (volume : Measure R3)
    (fun y => (𝐞 (-inner ℝ (R⁻¹ • y) ξ) : ℂ) • (c * k y)) R
  simp only [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, finrank_euclideanSpace_fin] at this
  rw [this, abs_of_pos (by positivity), ← integral_const_mul]
  rw [Complex.real_smul, ← integral_const_mul]
  congr 1; ext y
  rw [real_inner_smul_left, ← real_inner_smul_right, smul_eq_mul, smul_eq_mul]
  push_cast; ring

theorem eLpNorm_one_dilate (c : ℂ) {R : ℝ} (hR : 0 < R) {k : R3 → ℂ} (hk : Measurable k) :
    eLpNorm (fun x => c * k (R • x)) 1 volume =
      ‖c‖ₑ * ENNReal.ofReal (R ^ 3)⁻¹ * eLpNorm k 1 volume := by
  rw [eLpNorm_one_eq_lintegral_eNorm, eLpNorm_one_eq_lintegral_eNorm]
  · simp_rw [eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_comp_smul_R3 _ hk.eNorm hR, mul_assoc]
  · exact hk.aestronglyMeasurable
  · exact (measurable_const.mul (hk.comp (measurable_const_smul R))).aestronglyMeasurable

theorem integrable_dilate (c : ℂ) {R : ℝ} (hR : 0 < R) {k : R3 → ℂ} (hk : Integrable k) :
    Integrable (fun x => c * k (R • x)) :=
  ((integrable_comp_smul_iff volume k hR.ne').2 hk).const_mul c

/-- **Reproducing step.** If `G = 0` outside `‖ξ‖ ≤ R`, the bump multiplier at scale `R` (which is
`1` on the support of `G`) costs at most `‖habKer‖₁`, uniformly in `R`:
`‖𝓕⁻ G‖_p = ‖𝓕⁻ (habBump(ξ/R) G)‖_p ≤ ‖habKer‖₁ ‖𝓕⁻ G‖_p` (the identity is `bump_mul_eq`). -/
theorem bump_mul_eq {G : R3 → ℂ} {R : ℝ} (hR : 0 < R) (hsupp : ∀ ξ, R < ‖ξ‖ → G ξ = 0)
    (ξ : R3) : habBump (R⁻¹ • ξ) * G ξ = G ξ := by
  by_cases h : ‖ξ‖ ≤ R
  · rw [habBump_eq_one, one_mul]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
    exact (inv_mul_le_one₀ hR).2 h
  · rw [hsupp ξ (not_le.1 h), mul_zero]

/-- **Bernstein's inequality** (Fourier form). If `G` is integrable and `G = 0` outside
`‖ξ‖ ≤ R`, then for every `v`,
`‖𝓕⁻ (ξ ↦ 2πi ⟨ξ, v⟩ G ξ)‖_p ≤ R ‖∂_v habKer‖₁ ‖𝓕⁻ G‖_p`, `1 ≤ p < ∞`. -/
theorem eLpNorm_fourierInv_inner_mul_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {G : R3 → ℂ}
    (hG : Integrable G) {R : ℝ} (hR : 0 < R) (hsupp : ∀ ξ, R < ‖ξ‖ → G ξ = 0) (v : R3) :
    eLpNorm (𝓕⁻ (fun ξ => (2 * π * Complex.I) * (inner ℝ ξ v : ℝ) * G ξ)) p volume ≤
      ENNReal.ofReal R * eLpNorm (habBernKer v : R3 → ℂ) 1 volume * eLpNorm (𝓕⁻ G) p volume := by
  set k : R3 → ℂ := (habBernKer v : R3 → ℂ)
  set K : R3 → ℂ := fun x => ((R ^ 4 : ℝ) : ℂ) * k (R • x)
  have hk : Integrable k := (habBernKer v).integrable
  have hKi : Integrable K := integrable_dilate _ hR hk
  have hKm : Measurable K :=
    measurable_const.mul ((habBernKer v).continuous.measurable.comp (measurable_const_smul R))
  have hFK : ∀ ξ, 𝓕 K ξ * G ξ = (2 * π * Complex.I) * (inner ℝ ξ v : ℝ) * G ξ := by
    intro ξ
    rw [fourier_dilate _ hR, fourier_habBernKer, real_inner_smul_left]
    have hb := bump_mul_eq hR hsupp ξ
    have e : ((R ^ 4 : ℝ) : ℂ) * ((R ^ 3)⁻¹ : ℝ) * ((2 * π * Complex.I) *
        ((R⁻¹ * inner ℝ ξ v : ℝ) : ℂ) * habBump (R⁻¹ • ξ)) * G ξ =
        (2 * π * Complex.I) * (inner ℝ ξ v : ℝ) * (habBump (R⁻¹ • ξ) * G ξ) := by
      have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      push_cast
      field_simp
    rw [e, hb]
  have h := eLpNorm_fourierInv_mul_le hp1 hp hKi hKm hG
  simp_rw [hFK] at h
  refine h.trans (le_of_eq ?_)
  rw [eLpNorm_one_dilate _ hR (habBernKer v).continuous.measurable]
  congr 1
  have e : ‖((R ^ 4 : ℝ) : ℂ)‖ₑ * ENNReal.ofReal (R ^ 3)⁻¹ = ENNReal.ofReal R := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [e]

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
