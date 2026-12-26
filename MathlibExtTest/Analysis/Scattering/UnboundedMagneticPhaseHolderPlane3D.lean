/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseHolderPlane3D

/-! Twin of `UnboundedMagneticPhaseHolderPlane3D`: axiom guard, and the frozen statement d3 v2
(`a2/d5c/D3_HOLDER_FREEZE_v2.lean`) restated verbatim and closed by `cauchyPhase_holder_plane`. -/

open MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.UnboundedMagneticPhaseHolderPlane3D

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseHolderPlane3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseHolderPlane3D.cauchyPhase_holder_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchyPhase_holder_plane

/-- The frozen statement (v2), verbatim. -/
example :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ζ0 : Fin 3 → ℂ), IsUnitCR ζ0 → ∀ g : R3 → ℂ, Continuous g →
      (∀ y, 1 < ‖y‖ → g y = 0) → ∀ B : ℝ≥0∞, B ≠ ⊤ →
      (∀ x, eLpNorm (fun w : ℂ => g (x - planeMap ζ0 w)) 3 volume ≤ B) →
      ∀ (x : R3) (η : ℂ),
        ‖cauchyPhase ζ0 g (x + planeMap ζ0 η) - cauchyPhase ζ0 g x‖ ≤ K * B.toReal * ‖η‖ ^ (1 / 3 : ℝ)
    := cauchyPhase_holder_plane

end MathlibExtTest.UnboundedMagneticPhaseHolderPlane3D
