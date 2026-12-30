/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConformalCollarGradInjectivityEuclid3D

/-!
# Tests for `ConformalCollarGradInjectivityEuclid3D`

Axiom audit, negative controls (each load-bearing hypothesis of the bridge is removed and the same
closing term fails, while it succeeds with all of them present), and the twin: with the frozen
Euclidean weight, BR-12c-2's linear rigidity theorem has no hypothesis left. Since that weight is
the weight of `f = 0`, the twin's conclusion is about `f = 0` only (FLAT AND FROZEN ONLY).
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D (euclidG euclidDg)
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D (ShellXRayVanishes)
open MathlibExt.Analysis.Scattering.ConformalCollarGradInjectivityEuclid3D
open Set

/-! ## Negative controls -/

example {r₀ ρ R : ℝ} (hρ : r₀ ≤ ρ) {h : E3 → ℝ} {w : E3 → E3} (hh : ContDiff ℝ 1 h)
    (hR : ∀ z, ‖z‖ = R → h z = 0)
    (hw : ∀ x ∈ outerShell3D r₀ R, ∀ u, euclid3D x (w x) u = fderiv ℝ h x u)
    (hdata : ∀ (γ γ' γ'' : ℝ → E3) (T : ℝ),
      IsUnitShellGeodesic3D euclid3D (fun _ _ _ => 0) γ γ' γ'' r₀ R T →
      ‖γ (-T)‖ = R → ‖γ T‖ = R → (∀ t ∈ Icc (-T) T, ρ ≤ ‖γ t‖) →
      chordTransform euclid3D (euclidChordFlow r₀ R).DΦ₂ w γ γ' T = 0) :
    ShellXRayVanishes euclidG euclidDg ρ R h := by
  fail_if_success
    (clear hdata
     exact shellXRayVanishes_of_chordTransform_euclid hρ hh hR hw (by assumption))
  fail_if_success
    (clear hw
     exact shellXRayVanishes_of_chordTransform_euclid hρ hh hR (by assumption) hdata)
  fail_if_success
    (clear hR
     exact shellXRayVanishes_of_chordTransform_euclid hρ hh (by assumption) hw hdata)
  exact shellXRayVanishes_of_chordTransform_euclid hρ hh hR hw hdata

/-! ## Twin: the linear rigidity theorem with every hypothesis proved -/

-- With the frozen Euclidean weight the named injectivity hypothesis is now a theorem, so every
-- hypothesis of BR-12c-2's theorem is discharged at `f = 0`. The conclusion `(fun _ => 0) z = 0` is
-- true by `rfl`: this twin only shows that #1579's hypotheses can hold together (at `f = 0`), not
-- any rigidity. The weight is that of `f = 0`: flat and frozen only.
example : ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : E3 => (0 : ℝ)) z = 0 :=
  conditional_conformal_outer_shell_rigidity_linear_3D (by norm_num) (by norm_num) one_pos
    euclid_collarMetricBounds euclid_collarMetricBounds
    (funext fun z => (conformalChange_eq_of_eq_zero rfl _).symm) contDiff_const (fun _ _ => rfl)
    (euclidChordFlow _ _) (euclid_hypotheses 3).2 (collarGradInjectivity_euclid (by norm_num))

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.ConformalCollarGradInjectivityEuclid3D.inner_fst_chordTransform_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_fst_chordTransform_euclid

/--
info: 'MathlibExt.Analysis.Scattering.ConformalCollarGradInjectivityEuclid3D.shellXRayVanishes_of_chordTransform_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellXRayVanishes_of_chordTransform_euclid

/--
info: 'MathlibExt.Analysis.Scattering.ConformalCollarGradInjectivityEuclid3D.collarGradInjectivity_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collarGradInjectivity_euclid
