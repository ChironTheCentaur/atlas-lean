/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchShearDet3D
import MathlibExt.Analysis.Scattering.LaunchBoxCurved3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchShearDet3D`

Non-vacuity: every hypothesis of `abs_det_boxJac_sub_one_le` is met at the curved box
`curvPsi 1`, `z = 0`, `Δ = e₁`, `a = 1/2`, `t = 2⁻²²` with its own coefficients `2, 2, 0`, taking
`ε₀ = ε₁ = Σᵢⱼ |Eᵢⱼ|` and `γ = |g₁| + |g₂|`. (The sharp values of `ε₀, ε₁` come from the row
split, `LaunchRowSplit3D`.)
-/

namespace MathlibExtTest.LaunchShearDet3D

open MathlibExt.Analysis.Scattering.LaunchShearDet3D
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (Δ₁)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat modelMat)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchShearDet3D.det_shear_add'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms det_shear_add

/-- info:
'MathlibExt.Analysis.Scattering.LaunchShearDet3D.det_boxJac_shear'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms det_boxJac_shear

/-- info:
'MathlibExt.Analysis.Scattering.LaunchShearDet3D.abs_det_one_add_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_det_one_add_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchShearDet3D.abs_det_boxJac_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_det_boxJac_sub_one_le

/-- The entrywise hypothesis is met by `F = 0`, `φ = 0`. -/
example : |(1 + (0 : Matrix (Fin 3) (Fin 3) ℝ)).det - 1| ≤
    3 * 0 + 6 * (0 : ℝ) ^ 2 + 6 * (0 : ℝ) ^ 3 :=
  abs_det_one_add_sub_le (0 : Matrix (Fin 3) (Fin 3) ℝ) (φ := 0) (fun _ _ => by simp)

/-- **Non-vacuity at the curved box.** -/
example : True := by
  set E := boxJacMat (curvPsi 1) 0 (1 / 2) (1 / 4194304) Δ₁ - modelMat 2 2 0 Δ₁
  have hsum : ∀ i j, |E i j| ≤ ∑ k : Fin 3, ∑ l : Fin 3, |E k l| := fun i j =>
    (Finset.single_le_sum (f := fun l => |E i l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l : Fin 3, |E k l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have := abs_det_boxJac_sub_one_le (curvPsi 1) 0 (1 / 2) (1 / 4194304) Δ₁ 2 2 0
    (γ := |modelG 2 2 0 Δ₁ 1| + |modelG 2 2 0 Δ₁ 2|) hsum (fun i j _ => hsum i j)
    (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  trivial

end MathlibExtTest.LaunchShearDet3D
