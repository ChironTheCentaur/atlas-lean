/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GlobalCapDuality3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.GlobalCapDuality3D`

* Axiom guards for every declaration of the module.
* `capHalfNorm_indicator_pos`: on the cap `d = r = 1`, `η = 1/2`, the duality bound is not `0 ≤ 0`:
  for `F` the indicator of the cap and a test function equal to `1` on the unit ball its left side
  is positive, so `capHalfNorm` of `F` is positive for every `0 < h ≤ 1`.
* `exists_frame_hdual`: the frame hypothesis of `exists_hdual` can be met for every `x₀`.
* `shell_excluded`: for `d = 0` (a spherical shell) the lens condition of `exists_hdual` fails.
-/

namespace MathlibExtTest.Analysis.Scattering.GlobalCapDuality3D

open MeasureTheory Set Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.sq_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_pairing_le

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.continuous_unchart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_unchart

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.continuous_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_chart

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.contDiffAt_unchart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_unchart

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.exists_chartD_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_chartD_eq

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.exists_chart_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_chart_test

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.capHalfNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capHalfNorm

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.capHalfNorm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capHalfNorm_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.scaled_cap_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scaled_cap_mem

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.exists_cap_duality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cap_duality

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.lens_third_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lens_third_coord

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.exists_hdual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_hdual

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapDuality3D.lensCapCoercivity_of_boxes_capHalfNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lensCapCoercivity_of_boxes_capHalfNorm

/-! ## Controls -/

/-- The third unit vector. -/
noncomputable abbrev e₂ : E3 := EuclideanSpace.single 2 1

theorem norm_e₂ : ‖e₂‖ = 1 := by simp

theorem ball_subset_lensCap : Metric.ball ((3 / 4 : ℝ) • e₂) (1 / 4) ⊆ lensCap e₂ 1 1 (1 / 2) := by
  intro z hz
  rw [mem_ball_iff_norm] at hz
  have h34 : ‖(3 / 4 : ℝ) • e₂‖ = 3 / 4 := by rw [norm_smul, norm_e₂]; norm_num
  have h74 : ‖(7 / 4 : ℝ) • e₂‖ = 7 / 4 := by rw [norm_smul, norm_e₂]; norm_num
  refine ⟨?_, ?_⟩
  · have := norm_le_norm_add_norm_sub' z ((3 / 4 : ℝ) • e₂)
    linarith
  · have h := norm_sub_norm_le ((7 / 4 : ℝ) • e₂) ((3 / 4 : ℝ) • e₂ - z)
    have e : (7 / 4 : ℝ) • e₂ - ((3 / 4 : ℝ) • e₂ - z) = z + (1 : ℝ) • e₂ := by module
    rw [e, h74, norm_sub_rev] at h
    linarith

theorem measurableSet_cap : MeasurableSet (lensCap e₂ 1 1 (1 / 2)) :=
  (measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_lt measurable_const (measurable_id.add_const _).norm)

/-- **Non-vacuity**: the norm of the indicator of the cap is positive, by the duality bound. -/
theorem capHalfNorm_indicator_pos {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    0 < capHalfNorm 1 (LinearIsometryEquiv.refl ℝ E3) e₂ 1 ((1 + 1) * 1 - 1 / 2) h
      ((lensCap e₂ 1 1 (1 / 2)).indicator 1) := by
  obtain ⟨cd, hcd, H⟩ := exists_hdual (lam := 1) (r := 1) (d := 1) (η := 1 / 2)
    (O := LinearIsometryEquiv.refl ℝ E3) one_pos one_pos norm_e₂ one_pos (by norm_num)
    (by norm_num) (by simp)
  set A := lensCap e₂ 1 1 (1 / 2)
  have hA := measurableSet_cap
  have hF : CapFn e₂ 1 1 (1 / 2) (A.indicator (1 : E3 → ℝ)) :=
    ⟨measurable_one.indicator hA, ⟨1, fun z => by
      by_cases hz : z ∈ A <;> simp [hz]⟩, fun z hz => indicator_of_notMem hz _⟩
  let b : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  have key := H h hh h1 _ hF b b.contDiff b.hasCompactSupport
  set I := ∫ z, Real.exp (capDepth e₂ 1 1 (1 / 2) z / h) * A.indicator (1 : E3 → ℝ) z * b z
  have hI : 0 < I := by
    have e : I = ∫ z in A, Real.exp (capDepth e₂ 1 1 (1 / 2) z / h) := by
      rw [← integral_indicator hA]
      refine integral_congr_ae (.of_forall fun z => ?_)
      beta_reduce
      by_cases hz : z ∈ A
      · have : b z = 1 := b.one_of_mem_closedBall (by simpa using hz.1)
        rw [indicator_of_mem hz, indicator_of_mem hz, this, Pi.one_apply, mul_one, mul_one]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, zero_mul]
    have hc : Continuous fun z => Real.exp (capDepth e₂ 1 1 (1 / 2) z / h) := by
      unfold capDepth; fun_prop
    have hAb : A ⊆ Metric.closedBall 0 1 := fun z hz => by simpa using hz.1
    have hi : IntegrableOn (fun z => Real.exp (capDepth e₂ 1 1 (1 / 2) z / h)) A :=
      (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hAb
    rw [e, setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun z => (Real.exp_pos _).le) hi]
    have hs : Function.support (fun z => Real.exp (capDepth e₂ 1 1 (1 / 2) z / h)) = univ :=
      Function.support_eq_univ fun z => (Real.exp_pos _).ne'
    rw [hs, univ_inter]
    exact (Metric.measure_ball_pos volume _ (by norm_num)).trans_le
      (measure_mono ball_subset_lensCap)
  have hl : 0 < cd * h ^ 0 * I ^ 2 := by positivity
  exact pos_of_mul_pos_right (hl.trans_le key)
    (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))

/-- The frame of `exists_hdual` exists for every centre. -/
theorem exists_frame_hdual {r d η lam : ℝ} {x₀ : E3} (hl : 0 < lam) (hr : 0 < r) (hx : ‖x₀‖ = r)
    (hd : 0 < d) (hc : 0 ≤ (1 + d) * r - η)
    (hlens : (1 - d ^ 2) * r ^ 2 < ((1 + d) * r - η) ^ 2) :
    ∃ (O : E3 ≃ₗᵢ[ℝ] E3) (cd : ℝ), 0 < cd ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ F, CapFn x₀ d r η F →
      ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        cd * h ^ 0 * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z) ^ 2 ≤
          ((∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) *
            capHalfNorm lam O x₀ d ((1 + d) * r - η) h F := by
  obtain ⟨O, hO⟩ := exists_frame x₀
  obtain ⟨cd, hcd, H⟩ := exists_hdual hl hr hx hd hc hlens (hx ▸ hO)
  exact ⟨O, cd, hcd, H⟩

/-- A spherical shell, `d = 0`, does not meet the lens condition. -/
theorem shell_excluded {r η : ℝ} (hη : 0 ≤ η) (hηr : η ≤ r) :
    ¬ (1 - (0 : ℝ) ^ 2) * r ^ 2 < ((1 + 0) * r - η) ^ 2 := by
  nlinarith

end MathlibExtTest.Analysis.Scattering.GlobalCapDuality3D
