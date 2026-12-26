/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-!
# The Theorem A class at any `A`-support radius `R`

`HabMagClassR R ε₀ s t M P` is `HabMagClass ε₀ s t M P` with both radius-`1/2` conditions moved
to `R`: `A = 0` a.e. off `closedBall 0 R`, and `qDist P φ = 0` for tests supported off
`closedBall 0 R`. The `q`-data support radius `3/4` is unchanged. `habMagClassR_half`:
at `R = 1/2` it is `HabMagClass`. Shared by the q step (`R = 4/5`, the gauged pair of
`habGauge_spec`), A1 and A2 (`HabA2RateInR R`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D

open MeasureTheory Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **The class at radius `R`.** `HabMagClass` with `A` vanishing off `closedBall 0 R` and the
`qDist` support condition at `R`; everything else unchanged. -/
def HabMagClassR (R ε₀ s t M : ℝ) (P : MagPot) : Prop :=
  (∀ j, MemLp (P.A j) 3 volume) ∧
  (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → P.A j x = 0) ∧
  ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ ∧
  MemLp P.g0 3 volume ∧ (∀ j, MemLp (P.g j) 3 volume) ∧
  (∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → P.g0 x = 0) ∧
  (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → P.g j x = 0) ∧
  slobNorm t P.g0 + ∑ j, slobNorm t (P.g j) ≤ ENNReal.ofReal M ∧
  (∀ φ, IsTest φ → Disjoint (tsupport φ) (closedBall (0 : R3) R) → qDist P φ = 0) ∧
  ∀ u Gu, IsH10B u Gu → IsMagSolB P u Gu → u =ᵐ[volume] 0

/-- At `R = 1/2` the class at radius `R` is `HabMagClass`. -/
theorem habMagClassR_half (ε₀ s t M : ℝ) (P : MagPot) :
    HabMagClassR (1 / 2) ε₀ s t M P ↔ HabMagClass ε₀ s t M P :=
  Iff.rfl

end MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
