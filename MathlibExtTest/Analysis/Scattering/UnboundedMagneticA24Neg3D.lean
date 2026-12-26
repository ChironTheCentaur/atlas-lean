/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Metric Set Real
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)
open MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D (negRot)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `UnboundedMagneticA24Neg3D`: the statements, re-applied, and their axioms. -/

example (U : Rot) (x : E3) : rotU (negRot * U) x = -rotU U x :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.rotU_negRot_mul U x

example (U : Rot) : rotHabFrame (negRot * U) = (rotHabFrame U).neg :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.rotHabFrame_negRot_mul U

example (U : Rot) (j : Fin 3) :
    rotFrameZ (negRot * U) j = -rotFrameZ U j :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.rotFrameZ_negRot_mul U j

example (U : Rot) (x : E3) : jKer 0 U x = 1 :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.jKer_zero U x

example (ζ0 : Fin 3 → ℂ) (g : E3 → ℂ) (x : E3) :
    cauchyPhase (fun j => -ζ0 j) g x = -cauchyPhase ζ0 g x :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.cauchyPhase_neg_frame ζ0 g x

example {N : ℝ} (hN : 0 < N) {A : E3 → ℂ} (hA : Integrable A) (x : E3) :
    lpLow N (fun y => -A y) x = -lpLow N A x :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.lpLow_neg hN hA x

example {N : ℝ} (hN : 0 < N) (ψ : E3 → ℂ) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (x : E3) :
    gsOne ψ N (negRot * U) P.negA x = gsOne ψ N U P x :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.gsOne_negRot_negA hN ψ U hA x

example {N : ℝ} (hN : 0 < N) (ψ : E3 → ℂ) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (x : E3) :
    UnboundedMagneticA2AmpNorms3D.habPhase ψ N (negRot * U) P.negA x =
      cauchyPhase (rotFrameZ U) (fun y => -gsOne ψ N U P y) x :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.habPhase_negRot_negA hN ψ U hA x

example {χ ψ : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) {N : ℝ} (hN : 0 < N) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (x : E3) :
    habAmp χ ψ N (negRot * U) P.negA 0 x =
      χ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U)
        (fun y => -gsOne ψ N U P y) x) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.habAmp_negRot_negA_apply hχc hψc hN U hA x

example {χ ψ : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) (hψ0 : ∀ x : E3, 1 < ‖x‖ → ψ x = 0) {N : ℝ}
    (hN : 0 < N) (U : Rot) {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) (r : ℝ) {x : E3} (hχ : χ x = 1) :
    habAmp χ ψ N U P₁ r x * habAmp χ ψ N (negRot * U) P₂.negA 0 x =
      Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (fun x => ψ x * ∑ j, rotFrameZ U j *
          ((lpLow N (fun y => (P₁.A j y : ℂ)) x).re : ℂ) -
        ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₂.A j y : ℂ)) x).re : ℂ)) x) *
        jKer r U x :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.habAmp_prod_eq hχc hψc hψ0 hN U hA₁ hA₂ r hχ

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.rotU_negRot_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.rotU_negRot_mul

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.rotHabFrame_negRot_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.rotHabFrame_negRot_mul

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.rotFrameZ_negRot_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.rotFrameZ_negRot_mul

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.jKer_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.jKer_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.cauchyPhase_neg_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.cauchyPhase_neg_frame

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.lpLow_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.lpLow_neg

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.gsOne_negRot_negA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.gsOne_negRot_negA

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.habPhase_negRot_negA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.habPhase_negRot_negA

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.habAmp_negRot_negA_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.habAmp_negRot_negA_apply

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.habAmp_prod_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.habAmp_prod_eq

example : MeasurePreserving (fun U : Rot => negRot * U) rotRho rotRho :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.measurePreserving_negRot_mul

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.measurePreserving_negRot_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D.measurePreserving_negRot_mul
