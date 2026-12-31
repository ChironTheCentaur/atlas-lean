/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D

/-!
# Tests for `ConformalJacobiWeightOfExtension3D`

Axiom audit (including `DPhi_zero`, now the package field `D_zero`, and its proof from the other
fields `DPhi_zero_of_continuity`), and negative controls: the global constant
needs the extension's smoothness, and the explicit constant needs the bounds on `∇f` and `∇²f`.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
  (ConformalC2Extension conformalChordFlowOfMetric chordV PointwiseCoercive cutAccel
    conformalGen_eq_flat_of_eventuallyEq_zero)
open MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D
open MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D
open Set

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.fderiv_geoField_sub_flatGen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_geoField_sub_flatGen

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.exists_fderiv_cutSpray_sub_flatGen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_fderiv_cutSpray_sub_flatGen_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.isVarEqOn_DΦ₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isVarEqOn_DΦ₂

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.exists_varEq_near_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_varEq_near_flat

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.weight_sub_flat_le_of_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weight_sub_flat_le_of_extension

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.chordTransform_sub_flat_le_of_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordTransform_sub_flat_le_of_extension

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.conformalGen_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalGen_eq

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.isVarEqOn_chordGen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isVarEqOn_chordGen

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.chordGen_sub_flatGen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordGen_sub_flatGen_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.chordGen_eq_flatGen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordGen_eq_flatGen

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.weight_sub_flat_le_chord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weight_sub_flat_le_chord

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.exists_gradient_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_gradient_bounds

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.DPhi_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.DPhi_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.DPhi_zero_of_continuity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.DPhi_zero_of_continuity

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.cutSpray_fderiv_eq_flatGen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutSpray_fderiv_eq_flatGen

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightOfExtension3D.gradient_eq_zero_of_mem_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradient_eq_zero_of_mem_closure

/-! ## Negative controls -/

/-- The global constant needs the `C²` metric. -/
example {g : Form3D} (hg : ContDiff ℝ 2 g) (hco : PointwiseCoercive g) (R V : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ q : E6, ‖fderiv ℝ (geoField (cutAccel R V g)) q - flatGen‖ ≤ K := by
  fail_if_success
    (clear hg
     exact exists_fderiv_cutSpray_sub_flatGen_le (by assumption) hco R V)
  exact exists_fderiv_cutSpray_sub_flatGen_le hg hco R V

/-- The explicit constant needs the bound on `∇²f`. -/
example {f : E3 → ℝ} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M c₀' C' M' : ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds euclid3D Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f euclid3D) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f euclid3D c₀) {η η' η'' : ℝ → E3} {T C₁ C₂ : ℝ}
    (hη : IsUnitShellGeodesic3D (conformalChange f euclid3D) Dg₂ η η' η'' r₀ R T)
    (hC₁ : ∀ x ∈ outerShell3D r₀ R, ‖gradient f x‖ ≤ C₁)
    (hC₂ : ∀ x ∈ outerShell3D r₀ R, ‖fderiv ℝ (gradient f) x‖ ≤ C₂) :
    ∀ τ ∈ Icc 0 (2 * T),
      ‖chordGen (conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂ f (η (-T), η' (-T)) τ -
        flatGen‖ ≤ 3 * C₂ * chordV c₀ c₀' ^ 2 + 6 * C₁ * chordV c₀ c₀' := by
  fail_if_success
    (clear hC₂
     exact chordGen_sub_flatGen_le hR hc₀ hc₀' hg₁ hg₂ hE hη hC₁ (by assumption))
  exact chordGen_sub_flatGen_le hR hc₀ hc₀' hg₁ hg₂ hE hη hC₁ hC₂

/-- With `f = 0` near the position, the `g₂`-chord coefficient is flat. -/
example : chordGen (fun p _ => p) (fun _ : E3 => 0) (0, 0) 0 = flatGen := by
  have h := conformalGen_eq_flat_of_eventuallyEq_zero
    (f := fun _ : E3 => (0 : ℝ)) (x := (0 : E3)) Filter.EventuallyEq.rfl (0 : E3)
  exact h

/-- The cut-off spray's flatness needs `∇²f x = 0`. -/
example {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hco : PointwiseCoercive (conformalChange f euclid3D))
    (R V : ℝ) {x : E3} (h1 : gradient f x = 0) (h2 : fderiv ℝ (gradient f) x = 0) (v : E3) :
    fderiv ℝ (geoField (cutAccel R V (conformalChange f euclid3D))) (x, v) = flatGen := by
  fail_if_success
    (clear h2
     exact cutSpray_fderiv_eq_flatGen hf hco R V h1 (by assumption) v)
  exact cutSpray_fderiv_eq_flatGen hf hco R V h1 h2 v
