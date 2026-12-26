/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D

open MeasureTheory Metric
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D

/-! Statement freeze and axiom audit for MS5b-1 (smooth tests give `IsMagSolB`). -/

/-- **MS5b-1**, restated. -/
example {P : MagPot} {u : R3 → ℂ} {Gu : Fin 3 → R3 → ℂ} {R : ℝ} (hR : 1 < R)
    (hA : ∀ j, MemLp (fun x => (P.A j x : ℂ)) 3 (volume.restrict (ball (0 : R3) R)))
    (hg : ∀ j, MemLp (P.g j) 3 (volume.restrict (ball (0 : R3) R)))
    (hg0 : MemLp P.g0 (3 / 2) (volume.restrict (ball (0 : R3) R)))
    (hH1 : IsH1B u Gu) (hu : MemLp u 6 (volume.restrict (ball (0 : R3) R)))
    (hGu : ∀ j, MemLp (Gu j) 2 (volume.restrict (ball (0 : R3) R)))
    (hsm : ∀ θ, IsTest θ → tsupport θ ⊆ ball (0 : R3) R →
      ∫ x in ball (0 : R3) R, magIntegrand P u Gu θ (fun j => pd j θ) x = 0) :
    IsMagSolB P u Gu :=
  isMagSolB_of_smooth hR hA hg hg0 hH1 hu hGu hsm

example {w : R3 → ℂ} {Gw : Fin 3 → R3 → ℂ} (hw : IsH10B w Gw) (j : Fin 3) :
    ∀ᵐ x ∂volume, x ∉ ball (0 : R3) 1 → Gw j x = 0 :=
  ae_grad_eq_zero_of_isH10B hw j

example (P : MagPot) (u : R3 → ℂ) (Gu : Fin 3 → R3 → ℂ) (w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ)
    (x : R3) :
    magIntegrand P u Gu w Gw x = (∑ j, magAlpha P u Gu j x * Gw j x) + magBeta P u Gu x * w x :=
  magIntegrand_eq_lin P u Gu w Gw x

example (P : MagPot) (u : R3 → ℂ) (Gu : Fin 3 → R3 → ℂ) (j : Fin 3) (x : R3) :
    magAlpha P u Gu j x = Gu j x + Complex.I * (P.A j x : ℂ) * u x - P.g j x * u x := rfl

example (P : MagPot) (u : R3 → ℂ) (Gu : Fin 3 → R3 → ℂ) (x : R3) :
    magBeta P u Gu x =
      -(Complex.I * ∑ j, (P.A j x : ℂ) * (Gu j x + Complex.I * (P.A j x : ℂ) * u x)) +
        P.g0 x * u x - ∑ j, P.g j x * Gu j x := rfl

/-- Non-vacuity: every hypothesis but `IsH1B` holds for the zero potential and `u = 0`, and the
smooth-test hypothesis is the genuine form (it does not hold trivially for `u ≠ 0`). -/
example {R : ℝ} :
    (∀ θ, IsTest θ → tsupport θ ⊆ ball (0 : R3) R →
      ∫ x in ball (0 : R3) R, magIntegrand ⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩
        (fun _ => 0) (fun _ _ => 0) θ (fun j => pd j θ) x = 0) := by
  intro θ _ _
  simp [magIntegrand]

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D.isMagSolB_of_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMagSolB_of_smooth

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D.ae_grad_eq_zero_of_isH10B' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_grad_eq_zero_of_isH10B

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D.memLp_magAlpha' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_magAlpha

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D.memLp_magBeta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_magBeta

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D.magIntegrand_eq_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magIntegrand_eq_lin
