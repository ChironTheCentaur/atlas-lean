/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSlobInterp3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.UnboundedMagneticSlobInterp3D`

Axiom guard for the Gagliardo split `slobD_le_interp` (SLOB_INTERP.md, frozen 12-26) and the
frozen statement restated.
-/

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSlobInterp3D

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSlobInterp3D.slobD_le_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slobD_le_interp

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The frozen statement, restated. -/
example {s t : ℝ} (ht0 : 0 < t) (hts : t < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, AEStronglyMeasurable f volume → ∀ ρ : ℝ, 0 < ρ →
      slobD t f ≤ C * (ENNReal.ofReal (ρ ^ (3 * (s - t))) * slobD s f +
        ENNReal.ofReal (ρ ^ (-(3 * t))) * eLpNorm f 3 volume ^ (3 : ℝ)) :=
  slobD_le_interp ht0 hts hs1
