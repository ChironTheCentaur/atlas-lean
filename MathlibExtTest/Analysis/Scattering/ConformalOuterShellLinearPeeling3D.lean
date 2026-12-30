/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D

/-!
# Tests for `ConformalOuterShellLinearPeeling3D`

Axiom audit, negative controls (each load-bearing hypothesis is removed and the same closing tactic
fails, while it succeeds with all of them present), and a Euclidean twin in which every hypothesis
except the named injectivity hypothesis is proved.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open Set

/-! ## Negative controls -/

example {f : E3 → ℝ} {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C M c₀' C' M' : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    (hconf : g₂ = conformalChange f g₁) (hf : ContDiff ℝ 1 f) (hout : ∀ z, R ≤ ‖z‖ → f z = 0)
    (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hinj : CollarGradInjectivity g₁ Dg₁ F.DΦ₂ r₀ R) (z : E3) (hz : z ∈ outerShell3D r₀ R) :
    f z = 0 := by
  fail_if_success
    (clear hinj
     exact conditional_conformal_outer_shell_rigidity_linear_3D (Dg₁ := Dg₁) (Dg₂ := Dg₂)
       hr₀ hrR hc₀ hg₁ hg₂ hconf hf hout F (by assumption) (by assumption) z hz)
  fail_if_success
    (clear hlens
     exact conditional_conformal_outer_shell_rigidity_linear_3D (Dg₁ := Dg₁) (Dg₂ := Dg₂)
       hr₀ hrR hc₀ hg₁ hg₂ hconf hf hout F (by assumption) hinj z hz)
  fail_if_success
    (clear hconf
     exact conditional_conformal_outer_shell_rigidity_linear_3D (Dg₁ := Dg₁) (Dg₂ := Dg₂)
       hr₀ hrR hc₀ hg₁ hg₂ (by assumption) hf hout F hlens hinj z hz)
  fail_if_success
    (clear hout
     exact conditional_conformal_outer_shell_rigidity_linear_3D (Dg₁ := Dg₁) (Dg₂ := Dg₂)
       hr₀ hrR hc₀ hg₁ hg₂ hconf hf (by assumption) F hlens hinj z hz)
  exact conditional_conformal_outer_shell_rigidity_linear_3D (Dg₁ := Dg₁) (Dg₂ := Dg₂)
    hr₀ hrR hc₀ hg₁ hg₂ hconf hf hout F hlens hinj z hz

/-! ## The Euclidean twin -/

/-- `P_v` is not the zero map: for a Euclidean unit vector, `P_v v = v - 2 v = -v`. -/
example (v : E3) (hv : ‖v‖ = 1) : projP euclid3D 0 v v = -v := by
  have h1 : euclid3D 0 v v = 1 := by
    rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, hv, one_pow]
  rw [projP, h1]
  module

-- Every hypothesis except `CollarGradInjectivity` is proved for `g₁ = g₂ = euclid3D`, `f = 0`.
-- Since `f = 0` this witnesses the flow package only; it says nothing about injectivity.
example (hinj : CollarGradInjectivity euclid3D (fun _ _ _ => 0)
      (euclidChordFlow (1 / 2) 1).DΦ₂ (1 / 2) 1) :
    ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : E3 => (0 : ℝ)) z = 0 :=
  conditional_conformal_outer_shell_rigidity_linear_3D (by norm_num) (by norm_num) one_pos
    euclid_collarMetricBounds euclid_collarMetricBounds
    (funext fun z => (conformalChange_eq_of_eq_zero rfl _).symm) contDiff_const (fun _ _ => rfl)
    (euclidChordFlow _ _) (euclid_hypotheses 3).2 hinj

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D.su_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms su_identity

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D.conformal_accel_eq_projP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_accel_eq_projP

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D.chordTransform_grad_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordTransform_grad_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D.conditional_conformal_outer_shell_rigidity_linear_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conditional_conformal_outer_shell_rigidity_linear_3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D.euclidChordFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclidChordFlow
