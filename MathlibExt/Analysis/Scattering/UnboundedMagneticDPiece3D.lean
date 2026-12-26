/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticDAssemble3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D

/-!
# Piece (d) of the magnetic Theorem A, proved

`pieceD_holds : PieceDStmt`, the statement frozen in `a2/d5c/D_FREEZE.lean` v2 (sha c3d4adda).
`DAvgStmt` from `davg_core` (d5c-4) and `dMeas_holds` (d5c-3); `DJKerStmt` is `djKer_holds`.
`ampE` and `DJKerStmt` are those of `UnboundedMagneticDJKer3D` (the same frozen text).
-/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal ContDiff SchwartzMap

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticDPiece3D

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

open MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Frozen (v2), verbatim. -/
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
def PieceDStmt : Prop :=
  ∀ (R ε₀ s t M : ℝ), 1 / 3 < s → s < 1 → ∀ (ψ : 𝓢(R3, ℂ)), (∀ x, ‖ψ x‖ ≤ 1) →
    tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1 → ∀ (χ : 𝓢(R3, ℂ)), HasCompactSupport (χ : R3 → ℂ) →
    ∀ σ' : ℝ, 0 < σ' → σ' < 1 / 3 → DAvgStmt R ε₀ s t M ψ χ σ' ∧ DJKerStmt ψ χ σ'

theorem dAvg_holds (R ε₀ s t M : ℝ) (hs13 : 1 / 3 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) (χ : 𝓢(R3, ℂ))
    (hχ : HasCompactSupport (χ : R3 → ℂ)) (σ' : ℝ) (h0 : 0 < σ') (h13 : σ' < 1 / 3) :
    DAvgStmt R ε₀ s t M ψ χ σ' := by
  obtain ⟨C, hC, h⟩ := UnboundedMagneticDAssemble3D.davg_core R ε₀ s hs13 hs1 ψ hψ1 hψs χ hχ σ'
    h0 h13
  refine ⟨C, hC, fun P hL3 hm hv hsl N hN l => ⟨?_, h P hL3 hm hv hsl N hN l⟩⟩
  have hA := UnboundedMagneticDFourier3D.integrable_A_of_memLp hL3 hv
  exact UnboundedMagneticDJoint3D.dMeas_holds ψ hψs χ hχ σ' h0 N hN P hA l

/-- **Piece (d)**, proved. -/
theorem pieceD_holds : PieceDStmt := fun R ε₀ s t M hs13 hs1 ψ hψ1 hψs χ hχ σ' h0 h13 =>
  ⟨dAvg_holds R ε₀ s t M hs13 hs1 ψ hψ1 hψs χ hχ σ' h0 h13, djKer_holds ψ χ hψs hχ σ'⟩

end MathlibExt.Analysis.Scattering.UnboundedMagneticDPiece3D
