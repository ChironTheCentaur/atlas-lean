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

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D.norm_scatNormalMatSymθ_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_scatNormalMatSymθ_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D.norm_scatNormalMatSymθ_chi_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_scatNormalMatSymθ_chi_le

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D.norm_inner6_scatNormalOpSymθ_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_inner6_scatNormalOpSymθ_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D.inner6_scatNormalOpSymθ_self'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inner6_scatNormalOpSymθ_self

/-- Control: the zero angular weight gives the zero symbol entry. -/
example (F a₁ a₂ b ξ e₁ e₂ : ℝ) (i j : Fin 6) :
    scatNormalMatSymθ F a₁ a₂ b ξ e₁ e₂ (fun _ => 0) i j = 0 := by
  simp [scatNormalMatSymθ]

end MathlibExtTest.WeightedFrozenSymbol3D
