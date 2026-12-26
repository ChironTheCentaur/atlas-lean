/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticDPiece3D

/-! Twin of `UnboundedMagneticDPiece3D`: axiom guard, and the frozen `ampE`, `DAvgStmt`,
`DJKerStmt`, `PieceDStmt` of `a2/d5c/D_FREEZE.lean` v2 (sha c3d4adda) restated verbatim and
checked against the module's by `rfl`. -/

open MeasureTheory Metric
open scoped ENNReal ContDiff SchwartzMap

noncomputable section

namespace MathlibExtTest.UnboundedMagneticDPiece3D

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
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticDPiece3D.pieceD_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticDPiece3D.pieceD_holds

/-- Frozen, verbatim. -/
def ampE (ψ : R3 → ℂ) (N : ℝ) (U : Rot) (P : MagPot) (x : R3) : ℂ :=
  Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)

/-- Frozen, verbatim. -/
def DAvgStmt (R ε₀ s _t _M : ℝ) (ψ χ : 𝓢(R3, ℂ)) (σ' : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ P : MagPot, (∀ j, MemLp (P.A j) 3 volume) →
    (∀ j, Measurable (P.A j)) → (∀ j x, x ∉ closedBall (0 : R3) R → P.A j x = 0) →
    ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ →
    ∀ N : ℝ, 1 ≤ N → ∀ l : Fin 3,
      Measurable (fun U : Rot => wMassF (habV U) σ' (pd l fun x => χ x * ampE ψ N U P x) +
        wMassF (habV U) σ' (fun x => χ x * ampE ψ N U P x)) ∧
      ∫⁻ U, (wMassF (habV U) σ' (pd l fun x => χ x * ampE ψ N U P x) +
        wMassF (habV U) σ' (fun x => χ x * ampE ψ N U P x)) ^ 2 ∂rotRho ≤ ENNReal.ofReal C

/-- Frozen, verbatim. -/
def DJKerStmt (ψ χ : 𝓢(R3, ℂ)) (σ' : ℝ) : Prop :=
  ∀ (N : ℝ), 1 ≤ N → ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
    ∀ (U : Rot) (r : ℝ), 0 ≤ r → ∀ l : Fin 3,
      wMassF (habV U) σ' (pd l fun x => jKer r U x * (χ x * ampE ψ N U P x)) ≤
        wMassF (habV U) σ' (pd l fun x => χ x * ampE ψ N U P x) +
          ENNReal.ofReal (2 * Real.pi * r) * wMassF (habV U) σ' (fun x => χ x * ampE ψ N U P x)

/-- Frozen, verbatim. -/
def PieceDStmt : Prop :=
  ∀ (R ε₀ s t M : ℝ), 1 / 3 < s → s < 1 → ∀ (ψ : 𝓢(R3, ℂ)), (∀ x, ‖ψ x‖ ≤ 1) →
    tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1 → ∀ (χ : 𝓢(R3, ℂ)), HasCompactSupport (χ : R3 → ℂ) →
    ∀ σ' : ℝ, 0 < σ' → σ' < 1 / 3 → DAvgStmt R ε₀ s t M ψ χ σ' ∧ DJKerStmt ψ χ σ'

theorem ampE_eq : ampE = MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D.ampE := rfl

theorem dAvgStmt_eq :
    DAvgStmt = MathlibExt.Analysis.Scattering.UnboundedMagneticDPiece3D.DAvgStmt := rfl

theorem dJKerStmt_eq :
    DJKerStmt = MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D.DJKerStmt := rfl

theorem pieceDStmt_eq :
    PieceDStmt = MathlibExt.Analysis.Scattering.UnboundedMagneticDPiece3D.PieceDStmt := rfl

/-- The frozen statement, proved. -/
example : PieceDStmt := MathlibExt.Analysis.Scattering.UnboundedMagneticDPiece3D.pieceD_holds

end MathlibExtTest.UnboundedMagneticDPiece3D

end
