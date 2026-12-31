/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeightedFrozenColumns3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WeightedFrozenColumns3D`
-/

namespace MathlibExtTest.WeightedFrozenColumns3D

open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.WeightedFrozenColumns3D

/-- K1 control: at `θ = 0`, `η = (1, 0)` the column `E₂ = e_η ⊗ e_η` pairs to `1`. -/
example : ∑ j, rayVec 1 0 0 0 0 1 0 0 j * frameVec 1 0 2 j = 1 := by
  rw [sum_rayVec_frameVec _ _ _ _ _ _ _ _ (by norm_num)]
  simp [etaDir, perpDir, frameCoef]

/-- K1 control: there the column `E₀ = e_⊥ ⊗ e_⊥` pairs to `0` (`ω ⊥ e_⊥`). -/
example : ∑ j, rayVec 1 0 0 0 0 1 0 0 j * frameVec 1 0 0 j = 0 := by
  rw [sum_rayVec_frameVec _ _ _ _ _ _ _ _ (by norm_num)]
  simp [etaDir, perpDir, frameCoef]

/-- K2: `E₁` carries one factor `e_η`. -/
example (e₁ e₂ : ℝ) :
    (if frameFirst e₁ e₂ 1 = etaDir e₁ e₂ ∧ 1 = 2 then 1 else 0) +
      (if frameSecond e₁ e₂ 1 = etaDir e₁ e₂ ∧ 1 ≤ 1 then 1 else 0) = 1 :=
  frameFactors_eta_count e₁ e₂ (by norm_num)

/-- `c₁ = √2`. -/
example : frameCoef 1 = Real.sqrt 2 := by simp [frameCoef]

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenColumns3D.sum_rayVec_frameVec' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sum_rayVec_frameVec

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenColumns3D.frameFactors_eta_count' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frameFactors_eta_count

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenColumns3D.norm_colSym_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_colSym_le

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenColumns3D.sum_lamSym_tanVec' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sum_lamSym_tanVec

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenColumns3D.norm_lamSym_frame_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_lamSym_frame_le

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenColumns3D.norm_lamSym_frame_le_pow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_lamSym_frame_le_pow

end MathlibExtTest.WeightedFrozenColumns3D
