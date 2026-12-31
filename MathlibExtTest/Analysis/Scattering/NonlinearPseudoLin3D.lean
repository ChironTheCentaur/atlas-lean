/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D

/-!
# Tests for `NonlinearPseudoLin3D`

Axiom audit, negative controls (each load-bearing hypothesis is removed and the same closing term
fails, while it succeeds with all of them present), and a Euclidean twin in which every hypothesis
of the identity is proved.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D
open Set

namespace MathlibExtTest.Analysis.Scattering.NonlinearPseudoLin3D

/-! ## Negative controls -/

example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}
    (hc₀ : 0 < c₀) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    {γ γ' γ'' : ℝ → E3} {T : ℝ} (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T)
    (h1 : ‖γ (-T)‖ = R) (h2 : ‖γ T‖ = R) :
    ∫ s in (0 : ℝ)..2 * T, suIntegrand F γ γ' T s = 0 := by
  fail_if_success
    (clear hlens
     exact nonlinear_chord_identity hc₀ hg₁ F (by assumption) hγ h1 h2)
  fail_if_success
    (clear h1
     exact nonlinear_chord_identity hc₀ hg₁ F hlens hγ (by assumption) h2)
  fail_if_success
    (clear h2
     exact nonlinear_chord_identity hc₀ hg₁ F hlens hγ h1 (by assumption))
  fail_if_success
    (clear hc₀
     exact nonlinear_chord_identity (by assumption) hg₁ F hlens hγ h1 h2)
  exact nonlinear_chord_identity hc₀ hg₁ F hlens hγ h1 h2

/-! ## Euclidean twin: every hypothesis is proved -/

-- `g₁ = g₂ = euclid3D`: the package `euclidChordFlow` and the lens data `euclid_hypotheses` hold,
-- so the identity applies to every Euclidean shell chord. This shows the hypotheses can be met; as
-- `a₁ = a₂ = 0` the integrand is zero, so it says nothing about a pair with `g₁ ≠ g₂`.
example {γ γ' γ'' : ℝ → E3} {T : ℝ}
    (hγ : IsUnitShellGeodesic3D euclid3D (fun _ _ _ => 0) γ γ' γ'' (1 / 2) 1 T)
    (h1 : ‖γ (-T)‖ = 1) (h2 : ‖γ T‖ = 1) :
    ∫ s in (0 : ℝ)..2 * T, suIntegrand (euclidChordFlow (1 / 2) 1) γ γ' T s = 0 :=
  nonlinear_chord_identity one_pos euclid_collarMetricBounds (euclidChordFlow _ _)
    (euclid_hypotheses 3).2 hγ h1 h2

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D.accel_sub_eq_koszul_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms accel_sub_eq_koszul_diff

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D.chord_su_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_su_defect

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D.nonlinear_chord_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_chord_identity

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D.nonlinear_chord_identity_koszul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_chord_identity_koszul

end MathlibExtTest.Analysis.Scattering.NonlinearPseudoLin3D
