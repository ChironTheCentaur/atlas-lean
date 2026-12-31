/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellLensDataExtend3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellLensDataExtend3D`

* Axiom guards for every theorem of the module.
* The Euclidean instances of the two geometric hypotheses of the general form: the spheres beyond
  `S_R` are strictly convex (`shellsConvex_euclid`) and the metric is nondegenerate on `S_R`
  (`nondeg_euclid`); with them the general form applies to any pair that agrees with the
  Euclidean metric beyond `S_R` (`extend_euclid`).
* Negative controls: the general form needs the convexity, the nondegeneracy and the agreement of
  the derivative fields; the V7 form needs the lens data on `S_R`.
-/

namespace MathlibExtTest.Analysis.Scattering.ShellLensDataExtend3D

open Set
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ShellLensDataExtend3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.exists_gt_of_deriv_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_gt_of_deriv_zero

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.hasDerivWithinAt_piece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivWithinAt_piece

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.hasDerivWithinAt_glue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivWithinAt_glue

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.exists_entry_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_entry_exit

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.norm_le_of_ends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_ends

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.sameShellLensData_extend_of_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sameShellLensData_extend_of_convex

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.upper_pos_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms upper_pos_of_bounds

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.deriv_nonneg_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_nonneg_of_bounds

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.convexConst_le_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convexConst_le_of_bounds

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.shellsConvex_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellsConvex_of_bounds

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.nondeg_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nondeg_of_bounds

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.fderiv_eq_zero_of_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_eq_zero_of_vanish

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.conformalChange_eq_of_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalChange_eq_of_vanish

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.deriv_eq_of_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_eq_of_conformal

/--
info: 'MathlibExt.Analysis.Scattering.ShellLensDataExtend3D.sameShellLensData_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sameShellLensData_extend

/-! ## Euclidean instances -/

/-- The derivative field of the Euclidean metric. -/
def euclidD : E3 → E3 → E3 → E3 →L[ℝ] ℝ := fun _ _ _ => 0

/-- Euclidean geodesics have zero acceleration. -/
lemma euclid_accel {x v a : E3} (ha : ∀ w, euclid3D x a w + koszulForm euclidD x v w = 0) :
    a = 0 := by
  have h := ha a
  have h' : inner ℝ a a = 0 := by
    rw [← innerSL_apply_apply (𝕜 := ℝ)]
    simp only [euclid3D, euclidD, koszulForm, zero_apply, mul_zero, sub_zero, add_zero] at h
    exact h
  exact inner_self_eq_zero.1 h'

/-- The Euclidean spheres are strictly convex. -/
theorem shellsConvex_euclid (R R' : ℝ) : ShellsConvex euclid3D euclidD R R' := by
  intro x _ _ v a _ hv ha
  rw [euclid_accel ha, inner_zero_right, add_zero]
  have hv' : inner ℝ v v = 1 := by rw [← innerSL_apply_apply (𝕜 := ℝ)]; exact hv
  rw [← real_inner_self_eq_norm_sq, hv']
  norm_num

/-- The Euclidean metric is nondegenerate. -/
theorem nondeg_euclid (R : ℝ) :
    ∀ x : E3, ‖x‖ = R → ∀ a : E3, (∀ w, euclid3D x a w = 0) → a = 0 := by
  intro x _ a ha
  have h := ha a
  have h' : inner ℝ a a = 0 := by rw [← innerSL_apply_apply (𝕜 := ℝ)]; exact h
  exact inner_self_eq_zero.1 h'

/-- Any pair that agrees with the Euclidean metric beyond `S_R` and has its lens data on `S_R` has
it on every larger sphere. -/
theorem extend_euclid {g₂ : Form3D} {Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R R' : ℝ}
    (hRR' : R < R') (hg : ∀ x : E3, R ≤ ‖x‖ → ‖x‖ ≤ R' → g₂ x = euclid3D x)
    (hDg : ∀ x : E3, R ≤ ‖x‖ → ‖x‖ ≤ R' → Dg₂ x = euclidD x)
    (h : SameShellLensData euclid3D g₂ euclidD Dg₂ r₀ R) :
    SameShellLensData euclid3D g₂ euclidD Dg₂ r₀ R' :=
  sameShellLensData_extend_of_convex hRR' hg hDg (shellsConvex_euclid R R') (nondeg_euclid R) h

/-! ## Negative controls -/

/-- Each geometric hypothesis of the general form is used: with it cleared, the general form no
longer applies. -/
example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R R' : ℝ} (hRR' : R < R')
    (hg : ∀ x : E3, R ≤ ‖x‖ → ‖x‖ ≤ R' → g₂ x = g₁ x)
    (hDg : ∀ x : E3, R ≤ ‖x‖ → ‖x‖ ≤ R' → Dg₂ x = Dg₁ x) (hconv : ShellsConvex g₁ Dg₁ R R')
    (hnd : ∀ x : E3, ‖x‖ = R → ∀ a : E3, (∀ w, g₁ x a w = 0) → a = 0)
    (h : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R' := by
  fail_if_success
    clear hconv
    exact sameShellLensData_extend_of_convex hRR' hg hDg ‹_› hnd h
  fail_if_success
    clear hnd
    exact sameShellLensData_extend_of_convex hRR' hg hDg hconv ‹_› h
  fail_if_success
    clear hDg
    exact sameShellLensData_extend_of_convex hRR' hg ‹_› hconv hnd h
  exact sameShellLensData_extend_of_convex hRR' hg hDg hconv hnd h

/-- The V7 form needs the lens data on `S_R`. -/
example : SameShellLensDataExtendStatement := by
  intro f g₁ g₂ Dg₁ Dg₂ r₀ R R' c₀ C M c₀' C' M' hr₀ hrR hRR' hc₀ hg₁ hg₂ hconv hconf hf hf0 h
  fail_if_success
    clear h
    exact sameShellLensData_extend f g₁ g₂ Dg₁ Dg₂ r₀ R R' c₀ C M c₀' C' M' hr₀ hrR hRR' hc₀
      hg₁ hg₂ hconv hconf hf hf0 ‹_›
  exact sameShellLensData_extend f g₁ g₂ Dg₁ Dg₂ r₀ R R' c₀ C M c₀' C' M' hr₀ hrR hRR' hc₀
    hg₁ hg₂ hconv hconf hf hf0 h

end MathlibExtTest.Analysis.Scattering.ShellLensDataExtend3D
