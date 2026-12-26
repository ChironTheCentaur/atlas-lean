/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D

/-! Twin of `UnboundedMagneticDJKer3D`: axiom guard, and the frozen `ampE` + `DJKerStmt` of
`a2/d5c/D_FREEZE.lean` (sha 2ffe01c5) restated verbatim and checked against the module's. -/

open MeasureTheory Metric
open scoped ENNReal ContDiff SchwartzMap

noncomputable section

namespace MathlibExtTest.UnboundedMagneticDJKer3D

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
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D.djKer_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D.djKer_holds

/-- Frozen, verbatim. -/
def ampE (ψ : R3 → ℂ) (N : ℝ) (U : Rot) (P : MagPot) (x : R3) : ℂ :=
  Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)

/-- Frozen, verbatim. -/
def DJKerStmt (ψ χ : 𝓢(R3, ℂ)) (σ' : ℝ) : Prop :=
  ∀ (N : ℝ), 1 ≤ N → ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
    ∀ (U : Rot) (r : ℝ), 0 ≤ r → ∀ l : Fin 3,
      wMassF (habV U) σ' (pd l fun x => jKer r U x * (χ x * ampE ψ N U P x)) ≤
        wMassF (habV U) σ' (pd l fun x => χ x * ampE ψ N U P x) +
          ENNReal.ofReal (2 * Real.pi * r) * wMassF (habV U) σ' (fun x => χ x * ampE ψ N U P x)

theorem ampE_eq : ampE = MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D.ampE := rfl

theorem dJKerStmt_eq :
    DJKerStmt = MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D.DJKerStmt :=
  rfl

/-- The frozen statement, proved. -/
example (ψ χ : 𝓢(R3, ℂ)) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1)
    (hχ : HasCompactSupport (χ : R3 → ℂ)) (σ' : ℝ) : DJKerStmt ψ χ σ' :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D.djKer_holds ψ χ hψs hχ σ'

end MathlibExtTest.UnboundedMagneticDJKer3D

end
