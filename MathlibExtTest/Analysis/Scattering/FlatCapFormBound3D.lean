/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FlatCapFormBound3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FlatCapFormBound3D`

* Axiom guards for every declaration of the module.
* `capForm_indicator_pos`: on the cap `d = r = 1`, `η = 1/2` with core radius `1/4`, the cap form of
  the indicator of the cap is positive for all small `h`, by `exists_capForm_dual_lower`.
* `exists_box_bound`: the hypothesis `hbox` of `lensCapCoercivity_of_boxes` holds there for the grid
  partition of `GlobalCapBoxPatching3D`, not only for one box.
-/

namespace MathlibExtTest.Analysis.Scattering.FlatCapFormBound3D

open MeasureTheory Set Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.FlatCapFormBound3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.integral_div_le_of_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_div_le_of_pairing

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.contDiff_fourier_of_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_fourier_of_support

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.integral_partial_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_partial_sq

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.integrable_partial_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_partial_freq

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.chartW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chartW

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.chartEnergy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chartEnergy

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.chartEnergy_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chartEnergy_eq

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.slice_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slice_pairing

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.capW_symbol_lower_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capW_symbol_lower_scale

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.weight_arith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weight_arith

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.exists_freq_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_freq_lower

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.fourier_modulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_modulate

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.exists_half_le_slices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_half_le_slices

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.exists_chart_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_chart_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.chartDens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chartDens

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.chartDens_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chartDens_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.integral_chartDens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_chartDens

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.sq_three_arith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_three_arith

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.pull_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pull_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.integral_chart_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_chart_smul

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.chart_dens_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chart_dens_le

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.exists_chart_pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_chart_pull

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.scaled_cap_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scaled_cap_support

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.pairing_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairing_chart

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.capU_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capU_bound

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.exists_kernel_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_kernel_lower

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.exists_capForm_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_capForm_lower

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.capWeight_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capWeight_admissible

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.hbox_of_capForm_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hbox_of_capForm_lower

/--
info: 'MathlibExt.Analysis.Scattering.FlatCapFormBound3D.exists_capForm_dual_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_capForm_dual_lower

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

/-- **Non-vacuity**: the cap form of the indicator of the cap is positive for small `h`. -/
theorem capForm_indicator_pos : ∃ (h₀ : ℝ) (ψ : ℝ → ℝ), 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀,
    0 < capForm euclidG euclidDg (1 / 4) 1 e₂ 1 1 (1 / 2) (fun h => capWeight ψ e₂ 1 h) h
      ((lensCap e₂ 1 1 (1 / 2)).indicator 1) := by
  obtain ⟨S, h₀, κ, ψ, -, hh₀, hκ, -, -, H⟩ := exists_capForm_dual_lower (r₀ := 1 / 4) (R := 1)
    (r := 1) (d := 1) (η := 1 / 2) one_pos le_rfl one_pos norm_e₂ one_pos (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨h₀, ψ, hh₀, fun h hh => ?_⟩
  have hh0 : 0 < h := hh.1
  set A := lensCap e₂ 1 1 (1 / 2)
  have hA := measurableSet_cap
  have hF : CapFn e₂ 1 1 (1 / 2) (A.indicator (1 : E3 → ℝ)) :=
    ⟨measurable_one.indicator hA, ⟨1, fun z => by
      by_cases hz : z ∈ A <;> simp [hz]⟩, fun z hz => indicator_of_notMem hz _⟩
  let b : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  have key := H h hh _ hF b b.contDiff b.hasCompactSupport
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
  have hl : 0 < κ * h * I ^ 2 := by positivity
  exact pos_of_mul_pos_right (hl.trans_le key)
    (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))

/-- The box bound of the patching theorem holds for the grid partition, at every grid size. -/
theorem exists_box_bound : ∃ (h₀ κ : ℝ) (ψ : ℝ → ℝ), 0 < h₀ ∧ 0 < κ ∧
    ∀ (n : ℤ) (σ : ℝ), ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn e₂ 1 1 (1 / 2) F →
      ∀ j ∈ (Finset.univ : Finset (Cell n)),
      κ * capHalfNorm 1 (LinearIsometryEquiv.refl ℝ E3) e₂ 1 ((1 + 1) * 1 - 1 / 2) h
          (fun y => gridChi σ n j y * F y) ≤
        (h ^ 3)⁻¹ * capForm euclidG euclidDg (1 / 4) 1 e₂ 1 1 (1 / 2)
          (fun h => capWeight ψ e₂ 1 h) h (fun y => gridChi σ n j y * F y) := by
  obtain ⟨S, h₀, κ, ψ, -, hh₀, -, hκ, -, -, -, -, H⟩ := exists_capForm_lower (r₀ := 1 / 4) (R := 1)
    (r := 1) (d := 1) (η := 1 / 2) (O := LinearIsometryEquiv.refl ℝ E3) (lam := 1) one_pos le_rfl
    one_pos norm_e₂ one_pos (by norm_num) (by norm_num) (by norm_num) (by simp) one_pos
  exact ⟨h₀, κ, ψ, hh₀, hκ, fun n σ => hbox_of_capForm_lower H _ (χ := fun _ => gridChi σ n)
    (fun _ j => (continuous_iff_continuousAt.2 fun x =>
      (hasFDerivAt_gridChi σ n j x).continuousAt).measurable)
    (fun _ x => sum_gridChi_sq_le σ n x)⟩

end MathlibExtTest.Analysis.Scattering.FlatCapFormBound3D
