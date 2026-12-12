/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Sp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Sp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Sp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Sp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Sp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Sp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Sp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Sp7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Sp8

/-!
# Single Spin Final for `[0.5089, 0.5090] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [64..70]` for `ltS33` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS33_sp64_0 :
    ltS33_boxOk 64 ⟨260, 261, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_1 :
    ltS33_boxOk 64 ⟨261, 262, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_2 :
    ltS33_boxOk 64 ⟨262, 263, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_3 :
    ltS33_boxOk 64 ⟨263, 264, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_4 :
    ltS33_boxOk 64 ⟨264, 265, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_5 :
    ltS33_boxOk 64 ⟨265, 266, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_6 :
    ltS33_boxOk 64 ⟨266, 267, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_7 :
    ltS33_boxOk 64 ⟨267, 269, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_8 :
    ltS33_boxOk 64 ⟨269, 271, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_9 :
    ltS33_boxOk 64 ⟨271, 273, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_10 :
    ltS33_boxOk 64 ⟨273, 275, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_11 :
    ltS33_boxOk 64 ⟨275, 277, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_12 :
    ltS33_boxOk 64 ⟨277, 279, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_13 :
    ltS33_boxOk 64 ⟨279, 281, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_14 :
    ltS33_boxOk 64 ⟨281, 283, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_15 :
    ltS33_boxOk 64 ⟨283, 285, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_16 :
    ltS33_boxOk 64 ⟨285, 288, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp64_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      64 72 1 65 1 ltS33_sp64_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp64_16 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp66_0 :
    ltS33_boxOk 66 ⟨268, 269, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_1 :
    ltS33_boxOk 66 ⟨269, 270, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_2 :
    ltS33_boxOk 66 ⟨270, 271, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_3 :
    ltS33_boxOk 66 ⟨271, 272, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_4 :
    ltS33_boxOk 66 ⟨272, 273, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_5 :
    ltS33_boxOk 66 ⟨273, 274, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_6 :
    ltS33_boxOk 66 ⟨274, 275, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_7 :
    ltS33_boxOk 66 ⟨275, 277, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_8 :
    ltS33_boxOk 66 ⟨277, 279, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_9 :
    ltS33_boxOk 66 ⟨279, 281, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_10 :
    ltS33_boxOk 66 ⟨281, 283, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_11 :
    ltS33_boxOk 66 ⟨283, 285, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_12 :
    ltS33_boxOk 66 ⟨570, 573, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_13 :
    ltS33_boxOk 66 ⟨573, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp66_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      66 72 1 67 1 ltS33_sp66_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp66_13 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp68_0 :
    ltS33_boxOk 68 ⟨1104, 1107, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp68_1 :
    ltS33_boxOk 68 ⟨1107, 1110, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp68_2 :
    ltS33_boxOk 68 ⟨1110, 1113, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp68_3 :
    ltS33_boxOk 68 ⟨1113, 1116, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp68_4 :
    ltS33_boxOk 68 ⟨558, 561, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp68_5 :
    ltS33_boxOk 68 ⟨561, 564, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp68_6 :
    ltS33_boxOk 68 ⟨564, 567, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp68_7 :
    ltS33_boxOk 68 ⟨567, 570, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp68_8 :
    ltS33_boxOk 68 ⟨570, 573, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp68_9 :
    ltS33_boxOk 68 ⟨573, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp68_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      68 72 1 69 1 ltS33_sp68_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp68_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp68_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp68_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp68_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp68_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp68_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp68_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp68_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp68_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp68_9 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp70_0 :
    ltS33_boxOk 70 ⟨568, 569, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp70_1 :
    ltS33_boxOk 70 ⟨569, 570, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp70_2 :
    ltS33_boxOk 70 ⟨285, 286, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp70_3 :
    ltS33_boxOk 70 ⟨286, 287, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp70_4 :
    ltS33_boxOk 70 ⟨287, 288, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp70_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      70 72 1 71 1 ltS33_sp70_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp70_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp70_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp70_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp70_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp70_4 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp_all_ok :
    (List.range ltS33_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
        ltS33_m11 ltS33_m11Col ltS33_hsI
        ℓ 72 1 ((ℓ + 1 : ℕ) : ℤ) 1 (ltS33_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact ltS33_sp2_ok
  | 1 => exact ltS33_sp4_ok
  | 2 => exact ltS33_sp6_ok
  | 3 => exact ltS33_sp8_ok
  | 4 => exact ltS33_sp10_ok
  | 5 => exact ltS33_sp12_ok
  | 6 => exact ltS33_sp14_ok
  | 7 => exact ltS33_sp16_ok
  | 8 => exact ltS33_sp18_ok
  | 9 => exact ltS33_sp20_ok
  | 10 => exact ltS33_sp22_ok
  | 11 => exact ltS33_sp24_ok
  | 12 => exact ltS33_sp26_ok
  | 13 => exact ltS33_sp28_ok
  | 14 => exact ltS33_sp30_ok
  | 15 => exact ltS33_sp32_ok
  | 16 => exact ltS33_sp34_ok
  | 17 => exact ltS33_sp36_ok
  | 18 => exact ltS33_sp38_ok
  | 19 => exact ltS33_sp40_ok
  | 20 => exact ltS33_sp42_ok
  | 21 => exact ltS33_sp44_ok
  | 22 => exact ltS33_sp46_ok
  | 23 => exact ltS33_sp48_ok
  | 24 => exact ltS33_sp50_ok
  | 25 => exact ltS33_sp52_ok
  | 26 => exact ltS33_sp54_ok
  | 27 => exact ltS33_sp56_ok
  | 28 => exact ltS33_sp58_ok
  | 29 => exact ltS33_sp60_ok
  | 30 => exact ltS33_sp62_ok
  | 31 => exact ltS33_sp64_ok
  | 32 => exact ltS33_sp66_ok
  | 33 => exact ltS33_sp68_ok
  | 34 => exact ltS33_sp70_ok
  | _ + 35 => simp [ltS33_spinSpins] at hidx

theorem ltS33_excluded.{u, v} {ds de : ℝ}
    (hs0 : (5089 : ℝ) / 10000 ≤ ds) (hs1 : ds ≤ (5090 : ℝ) / 10000)
    (he0 : (127 : ℝ) / 100 ≤ de) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  ltS33_excluded_of_spins ltS33_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
