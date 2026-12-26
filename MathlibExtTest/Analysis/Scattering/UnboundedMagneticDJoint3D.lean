/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticDJoint3D

/-! Twin of `UnboundedMagneticDJoint3D`: axiom guard, and the frozen `DJointStmt` + `DMeasStmt` of
`a2/d5c/DJOINT_FREEZE.lean` (sha b9d359dc) restated verbatim and checked against the module's. -/

noncomputable section

open MeasureTheory Metric
open scoped ENNReal ContDiff SchwartzMap

namespace MathlibExtTest.UnboundedMagneticDJoint3D

open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticDJoint3D.dJoint_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticDJoint3D.dJoint_holds

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticDJoint3D.dMeas_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticDJoint3D.dMeas_holds

/-- Frozen, verbatim. -/
def DJointStmt : Prop :=
  ∀ (ψ : 𝓢(R3, ℂ)), tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1 → ∀ (N : ℝ), 1 ≤ N →
    ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) → ∀ l : Fin 3,
      Continuous (fun p : Rot × R3 => cauchyPhase (rotFrameZ p.1) (gsOne ψ N p.1 P) p.2) ∧
      Continuous (fun p : Rot × R3 => pd l (cauchyPhase (rotFrameZ p.1) (gsOne ψ N p.1 P)) p.2)

/-- Frozen, verbatim. -/
def DMeasStmt : Prop :=
  ∀ (ψ : 𝓢(R3, ℂ)), tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1 → ∀ (χ : 𝓢(R3, ℂ)),
    HasCompactSupport (χ : R3 → ℂ) → ∀ (σ' : ℝ), 0 < σ' → ∀ (N : ℝ), 1 ≤ N →
    ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) → ∀ l : Fin 3,
      Measurable (fun U : Rot =>
        wMassF (habV U) σ' (pd l fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)) +
        wMassF (habV U) σ' (fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)))

theorem dJointStmt_eq : DJointStmt = MathlibExt.Analysis.Scattering.UnboundedMagneticDJoint3D.DJointStmt := rfl

theorem dMeasStmt_eq : DMeasStmt = MathlibExt.Analysis.Scattering.UnboundedMagneticDJoint3D.DMeasStmt := rfl

/-- The frozen statements, proved. -/
example : DJointStmt := MathlibExt.Analysis.Scattering.UnboundedMagneticDJoint3D.dJoint_holds

example : DMeasStmt := MathlibExt.Analysis.Scattering.UnboundedMagneticDJoint3D.dMeas_holds

end MathlibExtTest.UnboundedMagneticDJoint3D

end
