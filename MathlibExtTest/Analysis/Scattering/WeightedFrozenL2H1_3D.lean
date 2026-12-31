/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D`
-/

namespace MathlibExtTest.WeightedFrozenL2H1_3D

open MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D

/-- `⟨2πν⟩_F` is even. -/
example (F : ℝ) (ν : MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D.E3) :
    zW F (-ν) = zW F ν := zW_neg F ν

/-- Control: at `ν = 0` the weight is `F` (so `zW` is the frozen `⟨ζ⟩`, not `|ζ|`). -/
example : zW 1 0 = 1 := by simp [zW]

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D.kSym_neg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kSym_neg

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D.fourier_conv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fourier_conv

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D.kernelEntry_l2_h1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kernelEntry_l2_h1

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D.kernelEntry_h1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kernelEntry_h1

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D.measurable_lamKernel'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms measurable_lamKernel

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D.norm_kSym_lamKernel_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_kSym_lamKernel_le

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D.lamEntry_l2_h1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lamEntry_l2_h1

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D.lamEntry_h1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lamEntry_h1

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D.fourier_matOp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fourier_matOp

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D.integral_weighted_le_of_symbol'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_weighted_le_of_symbol

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenL2H1_3D.multiplier_l2_h1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiplier_l2_h1

end MathlibExtTest.WeightedFrozenL2H1_3D
