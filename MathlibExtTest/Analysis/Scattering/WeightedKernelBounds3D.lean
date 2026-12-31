/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeightedKernelBounds3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WeightedKernelBounds3D`
-/

namespace MathlibExtTest.WeightedKernelBounds3D

open MathlibExt.Analysis.Scattering.WeightedKernelBounds3D

/-- `sheetConst` at amplitude bound `0` is `0`: a zero multiplier gives a zero sheet bound. -/
example (F S : ℝ) (χ : ℝ → ℝ) (κ M J₀ ε₁ Cl : ℝ) :
    MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D.sheetConst F S χ κ (0 * M) J₀ ε₁ Cl =
      0 := by
  rw [sheetConst_mul, zero_mul]

/-- info: 'MathlibExt.Analysis.Scattering.WeightedKernelBounds3D.weighted_sheet_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weighted_sheet_le

/-- info: 'MathlibExt.Analysis.Scattering.WeightedKernelBounds3D.weighted_launchKernel_abs_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weighted_launchKernel_abs_le

/-- info: 'MathlibExt.Analysis.Scattering.WeightedKernelBounds3D.remainder_launchKernel_abs_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms remainder_launchKernel_abs_le

end MathlibExtTest.WeightedKernelBounds3D
