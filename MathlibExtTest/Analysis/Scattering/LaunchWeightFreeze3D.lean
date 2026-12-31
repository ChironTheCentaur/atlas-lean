/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchWeightFreeze3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchWeightFreeze3D`
-/

namespace MathlibExtTest.LaunchWeightFreeze3D

open MathlibExt.Analysis.Scattering.LaunchWeightFreeze3D

/-- Control: with no cut (`ζ ≡ 1`) the remainder bound holds with room to spare. -/
example (F S : ℝ) (hF : 0 ≤ F) (hS : 0 ≤ S) (χ : ℝ → ℝ) (μ : ℝ) :
    |MathlibExt.Analysis.Scattering.KernelToBox3D.ownBendWeight F S χ 1 μ -
        MathlibExt.Analysis.Scattering.KernelToBox3D.ownBendWeightCut F S χ (fun _ => 1) 1 1 μ| ≤
      MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.chiMoment F S χ 1 / (2 * 1) *
        Real.exp (-F / (2 * 1)) * Real.exp (-F * μ ^ 2 / (4 * 1)) :=
  abs_ownBendWeight_sub_cut_le hF hS χ (fun _ _ _ => rfl) (fun _ => zero_le_one)
    (fun _ => le_rfl) one_pos one_pos μ

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightFreeze3D.ownBendWeight_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ownBendWeight_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightFreeze3D.abs_ownBendWeight_sub_cut_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_ownBendWeight_sub_cut_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightFreeze3D.differentiableAt_ownBendWeightCut'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms differentiableAt_ownBendWeightCut

end MathlibExtTest.LaunchWeightFreeze3D
