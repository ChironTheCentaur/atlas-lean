/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D`

Axiom guards; the refutation applied to #1541's flat test cap; the reduction applied to the same
cap, so that its only open input is the gauged estimate.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds convexConst)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D
open MeasureTheory Set

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.sum_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_coord

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.bilin_expand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bilin_expand

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.uniqueDiff_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueDiff_ball

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.dg_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dg_add_left

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.dg_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dg_smul_left

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.dg_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dg_symm

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.dg_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dg_add_right

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.dg_smul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dg_smul_right

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.dg_expand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dg_expand

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.g_expand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms g_expand

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.hasDerivWithinAt_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivWithinAt_coord

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.hasDerivWithinAt_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivWithinAt_form

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.hasDerivWithinAt_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivWithinAt_lie

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.fderiv_g_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_g_eq

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.quad_lieField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quad_lieField

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.integral_lieField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_lieField

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.tensorChordIntegral_lie_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorChordIntegral_lie_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.tensorCapForm_lie_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorCapForm_lie_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.norm_ee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ee

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.measurable_lieField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_lieField

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.lieField_eq_zero_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lieField_eq_zero_of_notMem

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.abs_g_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_g_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.abs_lieField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_lieField_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.not_tensorLensCapCoercivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_tensorLensCapCoercivity

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.gauged_of_tensorLensCapCoercivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gauged_of_tensorLensCapCoercivity

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.abs_quad_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_quad_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.norm_sq_le_of_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_le_of_unit

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.abs_tensorChordIntegral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_tensorChordIntegral_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.tensorChordIntegral_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorChordIntegral_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.abs_tensorCapForm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_tensorCapForm_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.tensorLensCapInjectivity_of_coercivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorLensCapInjectivity_of_coercivity

/-! ## The flat shell -/

/-- The Euclidean metric satisfies the bounds (as in #1541's tests). -/
theorem flat_bounds' (r₀ R : ℝ) :
    CollarMetricBounds euclid3D (fun _ _ _ => 0) r₀ R 1 1 0 := by
  refine ⟨fun x _ u w => ?_, continuousOn_const, fun x _ a b => hasFDerivWithinAt_const _ _ _,
    fun x _ w => ?_, fun x _ w => ?_, fun x _ u v w => by simp⟩
  · rw [euclid3D, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
  · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]

/-! ## The refutation applies to a concrete cap of the flat shell -/

/-- In the flat shell `1/2 ≤ ‖z‖ ≤ 1`, with #1541's test cap, the ungauged tensor hypothesis is
false. (#1541's own scalar hypothesis is open for this cap.) -/
example : ¬ TensorLensCapCoercivity euclid3D (fun _ _ _ => 0) (1 / 2) 1
      (EuclideanSpace.single 0 1) 1 1 (1 / 4) := by
  set x₀ : E3 := EuclideanSpace.single 0 1
  have hx : ‖x₀‖ = 1 := by simp [x₀]
  have h1 : ‖(9 / 10 : ℝ) • x₀‖ = 9 / 10 := by rw [norm_smul, hx]; norm_num
  have hz : ∀ z ∈ Metric.closedBall ((9 / 10 : ℝ) • x₀) (1 / 40),
      7 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 37 / 40 := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have a := norm_le_norm_add_norm_sub' z ((9 / 10 : ℝ) • x₀)
    have b := norm_le_norm_add_norm_sub z ((9 / 10 : ℝ) • x₀)
    have c : ‖(9 / 10 : ℝ) • x₀ - z‖ = ‖z - (9 / 10 : ℝ) • x₀‖ := norm_sub_rev _ _
    constructor <;> linarith
  refine not_tensorLensCapCoercivity one_pos (flat_bounds' _ _) one_pos one_pos le_rfl
    (x₁ := (9 / 10 : ℝ) • x₀) (ρ := 1 / 40) (by norm_num) (fun z hz' => ?_) (fun z hz' => ?_)
    (by rw [h1]; norm_num)
  · refine ball_subset_lensCap zero_le_one hx ?_ (by linarith [(hz z hz').2])
    rw [Metric.mem_ball, dist_eq_norm]
    rw [Metric.mem_closedBall, dist_eq_norm] at hz'
    have h2 : z - x₀ = (z - (9 / 10 : ℝ) • x₀) + (-(1 / 10) : ℝ) • x₀ := by module
    rw [h2]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, hx]; norm_num; linarith
  · exact ⟨by linarith [(hz z hz').1], by linarith [(hz z hz').2]⟩

/-- In the same cap every hypothesis of the reduction but the gauged estimate is met. -/
example (hco : GaugedTensorLensCapCoercivity euclid3D (fun _ _ _ => 0) (1 / 2) 1
      (EuclideanSpace.single 0 1) 1 1 (1 / 4)) {F : TField} (hFm : Measurable F)
    (hFs : IsSymmTField F) {m : ℝ} (hFb : ∀ z i j, |F z i j| ≤ m)
    (hF0 : ∀ z ∉ lensCap (EuclideanSpace.single 0 1) 1 1 (1 / 4), F z = 0)
    (hsol : IsCapSolenoidal euclid3D 1 (EuclideanSpace.single 0 1) 1 1 (1 / 4) F)
    (hI : ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b →
      ShellGeodesicOn euclid3D (fun _ _ _ => 0) γ γ' γ'' (1 / 2) 1 a b →
      ‖γ a‖ = 1 → ‖γ b‖ = 1 → s ∈ Icc a b → γ s ∈ lensCap (EuclideanSpace.single 0 1) 1 1 (1 / 4) →
      InCapCone (EuclideanSpace.single 0 1) 1 1 (1 / 4) (convexConst 1 1 0 ((1 + 1) * 1)) (γ s)
        (γ' s) → ∫ t in a..b, quad (F (γ t)) (γ' t) = 0) :
    ∀ i j, ∀ᵐ z, 0 < capDepth (EuclideanSpace.single 0 1) 1 1 (1 / 4) z → F z i j = 0 :=
  tensorLensCapInjectivity_of_coercivity one_pos one_pos le_rfl (flat_bounds' _ _) zero_le_one
    (by simp) le_rfl (by norm_num) (by norm_num) hco hFm hFs hFb hF0 hsol hI

/-- The gauged hypothesis is implied by the ungauged one, so it is the weaker of the two. -/
example {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R : ℝ} {x₀ : E3} {d r η : ℝ}
    (h : TensorLensCapCoercivity g Dg r₀ R x₀ d r η) :
    GaugedTensorLensCapCoercivity g Dg r₀ R x₀ d r η :=
  gauged_of_tensorLensCapCoercivity h

/-- `quad` is the quadratic form of the array: the identity gives `‖a‖²` on a coordinate vector. -/
example : quad (fun i j => if i = j then 1 else 0) (ee 1) = 1 := by
  simp [quad]

/-! ## Planted control for the symmetry condition

Without `IsSymmTField` both estimates would be asked for the constant skew array `skewA` on the
cap. It is a nonzero field in the class of `GaugedTensorLensCapCoercivity` minus the symmetry
condition, and the right side of the estimate is `0` for it: `quad` of it is `0`, so its chord
integrals and its form vanish, and it is cap-solenoidal. Pairing it with `skewA · ψ` for a bump
`ψ` in the cap makes the left side positive. The symmetry condition excludes it. -/

/-- A skew array: `1` at `(0, 1)`, `-1` at `(1, 0)`, `0` elsewhere. -/
def skewA : Fin 3 → Fin 3 → ℝ := fun i j =>
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- `skewA` on the flat test cap. -/
noncomputable def skewCap : TField :=
  (lensCap (EuclideanSpace.single 0 1) 1 1 (1 / 4)).indicator fun _ => skewA

theorem quad_skewCap (z v : E3) : quad (skewCap z) v = 0 := by
  by_cases hz : z ∈ lensCap (EuclideanSpace.single 0 1) 1 1 (1 / 4)
  · simp only [skewCap, indicator_of_mem hz, quad, skewA, Fin.sum_univ_three]
    norm_num
    ring
  · rw [skewCap, indicator_of_notMem hz]
    simp [quad]

theorem tensorChordIntegral_skewCap (z v : E3) :
    tensorChordIntegral euclid3D (fun _ _ _ => 0) (1 / 2) 1 skewCap z v = 0 := by
  unfold tensorChordIntegral
  split_ifs with h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hI⟩ := h.choose_spec
    simp only [quad_skewCap, intervalIntegral.integral_zero] at hI
    exact hI
  · rfl

theorem tensorCapForm_skewCap (W : ℝ → E3 → Dir → ℝ) (h : ℝ) :
    tensorCapForm euclid3D (fun _ _ _ => 0) (1 / 2) 1 (EuclideanSpace.single 0 1) 1 1 (1 / 4) W h
      skewCap = 0 := by
  simp [tensorCapForm, quad_skewCap]

theorem isCapSolenoidal_skewCap :
    IsCapSolenoidal euclid3D 1 (EuclideanSpace.single 0 1) 1 1 (1 / 4) skewCap := by
  intro u _ _ hsub
  have hint : ∀ x, u x ≠ 0 → x ∈ Metric.ball (0 : E3) 1 := fun x hx => by
    have h1 := hsub (subset_tsupport _ (Function.mem_support.2 hx))
    have h2 : interior (lensCap (EuclideanSpace.single 0 1) 1 1 (1 / 4)) ⊆
        interior (Metric.closedBall (0 : E3) 1) :=
      interior_mono fun z hz => mem_closedBall_zero_iff.2 hz.1
    rw [interior_closedBall _ one_ne_zero] at h2
    exact h2 h1
  have hs := lieField_symm one_pos (flat_bounds' (1 / 2) 1) hint
  have : ∀ z, ∑ i, ∑ j, skewCap z i j * lieField euclid3D 1 u z i j = 0 := fun z => by
    by_cases hz : z ∈ lensCap (EuclideanSpace.single 0 1) 1 1 (1 / 4)
    · simp only [skewCap, indicator_of_mem hz, skewA, Fin.sum_univ_three]
      norm_num
      rw [hs z 0 1]
      ring
    · rw [skewCap, indicator_of_notMem hz]
      simp
  simp [this]

/-- `skewCap` is not symmetric, so `IsSymmTField` is what excludes it. -/
theorem not_isSymmTField_skewCap : ¬ IsSymmTField skewCap := by
  intro h
  have hx : ‖(EuclideanSpace.single 0 1 : E3)‖ = 1 := by simp
  have hmem : (EuclideanSpace.single 0 1 : E3) ∈ lensCap (EuclideanSpace.single 0 1) 1 1 (1 / 4) :=
    ball_subset_lensCap zero_le_one hx (Metric.mem_ball_self (by norm_num)) hx.le
  have := h (EuclideanSpace.single 0 1) 0 1
  simp only [skewCap, indicator_of_mem hmem, skewA] at this
  norm_num at this

/--
info: 'MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D.lieField_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lieField_symm
