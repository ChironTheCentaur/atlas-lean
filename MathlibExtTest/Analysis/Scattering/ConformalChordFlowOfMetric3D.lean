/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D

/-!
# Tests for `ConformalChordFlowOfMetric3D`

Axiom audit, negative controls (the extension hypothesis and the injectivity hypothesis are each
removed and the same closing term fails), and a Euclidean twin in which the extension hypotheses
are proved, so `conformalChordFlowOfMetric` is instantiated.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open Set

/-! ## Negative controls -/

example {f : E3 → ℝ} {g₁ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C M c₀' C' M' : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) (hout : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hlens : SameShellLensData g₁ (conformalChange f g₁) Dg₁ Dg₂ r₀ R)
    (hinj : CollarGradInjectivity g₁ Dg₁
      (conformalChordFlowOfMetric (hr₀.trans hrR) hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ r₀ R)
    (z : E3) (hz : z ∈ outerShell3D r₀ R) : f z = 0 := by
  fail_if_success
    (clear hinj
     exact conformal_outer_shell_rigidity_linear_of_extension_3D hr₀ hrR hc₀ hc₀' hg₁ hg₂ hE
       hout hlens ‹_› z hz)
  exact conformal_outer_shell_rigidity_linear_of_extension_3D hr₀ hrR hc₀ hc₀' hg₁ hg₂ hE
    hout hlens hinj z hz

/-- The package needs the extension hypothesis. -/
noncomputable example {f : E3 → ℝ} {g₁ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C M c₀' C' M' : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) :
    ConformalChordFlow g₁ (conformalChange f g₁) Dg₁ Dg₂ r₀ R := by
  fail_if_success
    (clear hE
     exact conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ ‹_›)
  exact conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE

/-- The cut-off is inactive at the speed bound: on the shell the cut-off acceleration solves the
geodesic equation exactly. A cut-off that is `1` only below a smaller speed would not give this. -/
example {R V : ℝ} {x v : E3} (hx : ‖x‖ ≤ R) (hv : ‖v‖ ≤ V) : cutBump R V (x, v) = 1 :=
  cutBump_eq_one hx hv

/-! ## The Euclidean twin -/

lemma euclid_conformal_zero : conformalChange (fun _ => (0 : ℝ)) euclid3D = euclid3D :=
  funext fun _ => conformalChange_eq_of_eq_zero rfl _

lemma euclid_extension : ConformalC2Extension (fun _ => (0 : ℝ)) euclid3D 1 where
  metric := contDiff_const
  lower := fun x w => by
    rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
  factor := contDiff_const

lemma euclid_bounds₂ {r₀ R : ℝ} :
    CollarMetricBounds (conformalChange (fun _ => (0 : ℝ)) euclid3D) (fun _ _ _ => 0)
      r₀ R 1 1 0 := by
  rw [euclid_conformal_zero]; exact euclid_collarMetricBounds

/-- The package from the extension hypotheses, for `g₁ = euclid3D`, `f = 0`. -/
noncomputable example : ConformalChordFlow euclid3D (conformalChange (fun _ => (0 : ℝ)) euclid3D)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (1 / 2) 1 :=
  conformalChordFlowOfMetric one_pos one_pos one_pos euclid_collarMetricBounds euclid_bounds₂
    euclid_extension

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.fwdFlow_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fwdFlow_add

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.chord_flow_mem_and_speed_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_flow_mem_and_speed_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.varEq_DΦ₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms varEq_DΦ₂

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.gamma_conformal_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gamma_conformal_euclid

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.hasFDerivAt_geoField_confAccel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_geoField_confAccel

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.fderiv_geoField_cutAccel_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_geoField_cutAccel_conformal

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.chord_varEq_conformalGen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_varEq_conformalGen

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.conformalGen_eq_flat_of_eventuallyEq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalGen_eq_flat_of_eventuallyEq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.exists_norm_DΦ₂_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_norm_DΦ₂_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.continuousOn_fderiv_fwdFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousOn_fderiv_fwdFlow

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.hasFDerivAt_fwdFlow_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_fwdFlow_joint

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.contDiff_gamma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_gamma

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.conformalChordFlowOfMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalChordFlowOfMetric

/--
info: 'MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D.conformal_outer_shell_rigidity_linear_of_extension_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_outer_shell_rigidity_linear_of_extension_3D
