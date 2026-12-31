/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

import MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

/-!
# Tests for `LensCapCarlemanInjectivity3D`

Axiom audit, negative controls (each load-bearing hypothesis is removed and the same closing tactic
fails, while it succeeds with all of them present), and smoke tests in the flat shell
`1/2 ≤ ‖z‖ ≤ 1`.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds DerivLipschitz convexConst)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MeasureTheory Set

/-! ## Negative controls -/

section Controls

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {x₀ : E3}
  {r₀ R r c₀ C M d η : ℝ} {𝓕 : Set (E3 → ℝ)} {f : E3 → ℝ}

example (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R)
    (hη : η ≤ r - r₀) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hco : LensCapCoercivity g Dg r₀ R x₀ d r η) :
    LensCapInjectivity g Dg r₀ R (convexConst c₀ C M ((1 + d) * R)) 𝓕 x₀ d r η := by
  fail_if_success
    (clear hco
     refine lensCapInjectivity_of_coercivity hr₀ hc₀ hC hM hg hd hx hrR ?_ ?_ ?_ _ <;> assumption)
  fail_if_success
    (clear hconv
     refine lensCapInjectivity_of_coercivity hr₀ hc₀ hC hM hg hd hx hrR ?_ ?_ ?_ _ <;> assumption)
  fail_if_success
    (clear hη
     refine lensCapInjectivity_of_coercivity hr₀ hc₀ hC hM hg hd hx hrR ?_ ?_ ?_ _ <;> assumption)
  refine lensCapInjectivity_of_coercivity hr₀ hc₀ hC hM hg hd hx hrR ?_ ?_ ?_ _ <;> assumption

example (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hcap : ∀ x₀ : E3, r₀ < ‖x₀‖ → ‖x₀‖ ≤ R → ∃ d η : ℝ, 0 ≤ d ∧ 0 < η ∧ η ≤ ‖x₀‖ - r₀ ∧
      3 / (2 * c₀) * M * ((1 + d) * R) < 1 ∧ LensCapCoercivity g Dg r₀ R x₀ d ‖x₀‖ η)
    (hfc : ContinuousOn f (outerShell3D r₀ R))
    (hI : ShellXRayVanishes g Dg r₀ R f) : ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  fail_if_success
    (clear hcap
     refine shell_xray_injective_of_coercivity hr₀ hrR hc₀ hC hM hg ?_ ?_ ?_ <;> assumption)
  fail_if_success
    (clear hfc
     refine shell_xray_injective_of_coercivity hr₀ hrR hc₀ hC hM hg ?_ ?_ ?_ <;> assumption)
  fail_if_success
    (clear hI
     refine shell_xray_injective_of_coercivity hr₀ hrR hc₀ hC hM hg ?_ ?_ ?_ <;> assumption)
  refine shell_xray_injective_of_coercivity hr₀ hrR hc₀ hC hM hg ?_ ?_ ?_ <;> assumption

end Controls

/-! ## Smoke tests -/

/-- The Euclidean metric satisfies the bounds. -/
theorem flat_bounds (r₀ R : ℝ) :
    CollarMetricBounds euclid3D (fun _ _ _ => 0) r₀ R 1 1 0 := by
  refine ⟨fun x _ u w => ?_, continuousOn_const, fun x _ a b => hasFDerivWithinAt_const _ _ _,
    fun x _ w => ?_, fun x _ w => ?_, fun x _ u v w => by simp⟩
  · rw [euclid3D, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
  · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]

/-- In the flat shell every other hypothesis of the main theorem is met by a concrete cap, so the
coercivity estimate is the only open input. -/
example (hco : LensCapCoercivity euclid3D (fun _ _ _ => 0) (1 / 2) 1
      (EuclideanSpace.single 0 1) 1 1 (1 / 4)) :
    LensCapInjectivity euclid3D (fun _ _ _ => 0) (1 / 2) 1
      (convexConst 1 1 0 ((1 + 1) * 1)) univ (EuclideanSpace.single 0 1) 1 1 (1 / 4) :=
  lensCapInjectivity_of_coercivity (by norm_num) one_pos one_pos le_rfl (flat_bounds _ _)
    zero_le_one (by simp) le_rfl (by norm_num) (by norm_num) hco univ

/-- The hypothesis is not trivially true: with the zero metric family there are no unit-speed
geodesics, the form vanishes, and the estimate fails on a nonempty cap. -/
example : ¬ LensCapCoercivity 0 (fun _ _ _ => 0) (1 / 2) 1
      (EuclideanSpace.single 0 1) 1 1 (1 / 4) := by
  rintro ⟨S, B, h₀, c, k, W, hh₀, hc, -, -, H⟩
  set x₀ : E3 := EuclideanSpace.single 0 1
  have hx : ‖x₀‖ = 1 := by simp [x₀]
  -- without chords the form vanishes
  have hzero : ∀ h F, capForm 0 (fun _ _ _ => 0) (1 / 2) 1 x₀ 1 1 (1 / 4) W h F = 0 := by
    intro h F
    have h1 : ∀ z v, chordIntegral 0 (fun _ _ _ => 0) (1 / 2) 1 F z v = 0 := fun z v => by
      rw [chordIntegral]
      split_ifs with h2
      · obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, -⟩ := h2.choose_spec
        exact absurd (hγ.unit 0 ⟨ha.le, hb.le⟩) (by simp)
      · rfl
    simp only [capForm, h1, mul_zero, integral_zero]
  -- test with the indicator of the cap and a bump inside it
  let φ : ContDiffBump ((9 / 10 : ℝ) • x₀) := ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩
  have hcap : Metric.ball ((9 / 10 : ℝ) • x₀) (1 / 20) ⊆ lensCap x₀ 1 1 (1 / 4) := fun z hz => by
    rw [mem_ball_iff_norm] at hz
    have h1 : ‖(9 / 10 : ℝ) • x₀‖ = 9 / 10 := by rw [norm_smul, hx]; norm_num
    refine ball_subset_lensCap zero_le_one hx ?_ ?_
    · rw [mem_ball_iff_norm]
      have h2 : z - x₀ = (z - (9 / 10 : ℝ) • x₀) + (-(1 / 10) : ℝ) • x₀ := by module
      rw [h2]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, hx]; norm_num; linarith
    · have := norm_le_norm_add_norm_sub' z ((9 / 10 : ℝ) • x₀)
      linarith
  have h1 := H (h₀ / 2) ⟨by linarith, by linarith⟩ ((lensCap x₀ 1 1 (1 / 4)).indicator fun _ => 1)
    (measurable_const.indicator measurableSet_lensCap)
    ⟨1, fun z => by
      by_cases hz : z ∈ lensCap x₀ 1 1 (1 / 4)
      · rw [indicator_of_mem hz, abs_one]
      · rw [indicator_of_notMem hz, abs_zero]; exact zero_le_one⟩
    (fun z hz => indicator_of_notMem hz _) φ φ.contDiff φ.hasCompactSupport
  rw [hzero, mul_zero] at h1
  have h2 : 0 < ∫ z, Real.exp (capDepth x₀ 1 1 (1 / 4) z / (h₀ / 2)) *
      (lensCap x₀ 1 1 (1 / 4)).indicator (fun _ => (1 : ℝ)) z * φ z := by
    refine (integral_pos_iff_support_of_nonneg (fun z => ?_) ?_).2 ?_
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (indicator_nonneg (fun _ _ => zero_le_one) _)) φ.nonneg
    · have h3 : Integrable fun z => Real.exp (capDepth x₀ 1 1 (1 / 4) z / (h₀ / 2)) * φ z :=
        (((contDiff_capDepth.div_const _).exp.continuous).mul φ.continuous
          ).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
      refine (h3.indicator (measurableSet_lensCap (x₀ := x₀) (d := 1) (r := 1)
        (η := 1 / 4))).congr (ae_of_all _ fun z => ?_)
      dsimp only
      by_cases hz : z ∈ lensCap x₀ 1 1 (1 / 4)
      · rw [indicator_of_mem hz, indicator_of_mem hz, mul_one]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, zero_mul]
    · refine (Metric.measure_ball_pos volume ((9 / 10 : ℝ) • x₀)
        (by norm_num : (0 : ℝ) < 1 / 20)).trans_le
        (measure_mono fun z hz => ?_)
      have h4 : φ z = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
      rw [Function.mem_support, indicator_of_mem (hcap hz), h4, mul_one, mul_one]
      exact Real.exp_ne_zero _
  have : 0 < c * (h₀ / 2) ^ k * (∫ z, Real.exp (capDepth x₀ 1 1 (1 / 4) z / (h₀ / 2)) *
      (lensCap x₀ 1 1 (1 / 4)).indicator (fun _ => (1 : ℝ)) z * φ z) ^ 2 := by positivity
  linarith

/-! ## Axiom audit -/

/-- info: 'MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D.launch_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launch_unit

/-- info: 'MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D.chord_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chord_length_le

/-- info: 'MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D.abs_chordIntegral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_chordIntegral_le

/-- info: 'MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D.norm_lt_of_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_lt_of_mem_Ioo

/-- info: 'MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D.chordIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chordIntegral_eq

/-- info: 'MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D.exists_chord_of_small_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_chord_of_small_slope

/-- info: 'MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D.chordIntegral_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chordIntegral_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D.abs_capForm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_capForm_le

/-- info: 'MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D.sobolev_damped_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sobolev_damped_le

/-- info: 'MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D.nonpos_of_forall_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonpos_of_forall_le_exp

/-- info: 'MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D.lensCapInjectivity_of_coercivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lensCapInjectivity_of_coercivity

/-- info: 'MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D.shell_xray_injective_of_coercivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shell_xray_injective_of_coercivity
