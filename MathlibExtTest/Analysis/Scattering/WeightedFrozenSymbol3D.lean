/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D`
-/

namespace MathlibExtTest.WeightedFrozenSymbol3D

open MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D

/-- The direction factor vanishes on the axis `Δ_⊥ = 0`. -/
example (μ : ℝ → ℝ → ℝ) : dirFactor μ 0 = 0 := by simp [dirFactor]

/-- A constant weight `c` reads `c` off the axis. -/
example (c : ℝ) (Δ : MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.E3)
    (h : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0) : dirFactor (fun _ _ => c) Δ = c := by
  simp [dirFactor, h]

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D.fourier_dirKernel' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fourier_dirKernel

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D.fourier_dirKernel_one' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fourier_dirKernel_one

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D.integrable_dirKernel' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integrable_dirKernel

end MathlibExtTest.WeightedFrozenSymbol3D
