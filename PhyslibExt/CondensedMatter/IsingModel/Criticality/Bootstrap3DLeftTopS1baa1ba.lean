/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baSp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baSp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baSp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baSp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baSp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baSp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baSp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baSp7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baSp8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baSp9

/-!
# Single Spin Final for `[0.50178125, 0.501828125] x [1.09, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [58..68]` for `ltS1baa1ba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1baa1ba_sp58_0 :
    ltS1baa1ba_boxOk 58 ⟨236, 237, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_1 :
    ltS1baa1ba_boxOk 58 ⟨237, 238, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_2 :
    ltS1baa1ba_boxOk 58 ⟨238, 239, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_3 :
    ltS1baa1ba_boxOk 58 ⟨239, 241, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_4 :
    ltS1baa1ba_boxOk 58 ⟨241, 243, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_5 :
    ltS1baa1ba_boxOk 58 ⟨243, 245, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_6 :
    ltS1baa1ba_boxOk 58 ⟨245, 247, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_7 :
    ltS1baa1ba_boxOk 58 ⟨247, 249, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_8 :
    ltS1baa1ba_boxOk 58 ⟨249, 251, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_9 :
    ltS1baa1ba_boxOk 58 ⟨251, 253, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_10 :
    ltS1baa1ba_boxOk 58 ⟨253, 257, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_11 :
    ltS1baa1ba_boxOk 58 ⟨257, 261, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_12 :
    ltS1baa1ba_boxOk 58 ⟨261, 265, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_13 :
    ltS1baa1ba_boxOk 58 ⟨265, 269, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_14 :
    ltS1baa1ba_boxOk 58 ⟨269, 273, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_15 :
    ltS1baa1ba_boxOk 58 ⟨546, 553, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_16 :
    ltS1baa1ba_boxOk 58 ⟨553, 560, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp58_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      58 70 1 59 1 ltS1baa1ba_sp58_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp58_16 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1ba_sp60_0 :
    ltS1baa1ba_boxOk 60 ⟨244, 245, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_1 :
    ltS1baa1ba_boxOk 60 ⟨245, 246, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_2 :
    ltS1baa1ba_boxOk 60 ⟨246, 247, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_3 :
    ltS1baa1ba_boxOk 60 ⟨247, 249, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_4 :
    ltS1baa1ba_boxOk 60 ⟨249, 251, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_5 :
    ltS1baa1ba_boxOk 60 ⟨251, 253, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_6 :
    ltS1baa1ba_boxOk 60 ⟨253, 255, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_7 :
    ltS1baa1ba_boxOk 60 ⟨255, 257, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_8 :
    ltS1baa1ba_boxOk 60 ⟨257, 259, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_9 :
    ltS1baa1ba_boxOk 60 ⟨259, 263, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_10 :
    ltS1baa1ba_boxOk 60 ⟨263, 267, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_11 :
    ltS1baa1ba_boxOk 60 ⟨267, 271, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_12 :
    ltS1baa1ba_boxOk 60 ⟨271, 275, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_13 :
    ltS1baa1ba_boxOk 60 ⟨275, 280, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp60_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      60 70 1 61 1 ltS1baa1ba_sp60_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp60_13 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1ba_sp62_0 :
    ltS1baa1ba_boxOk 62 ⟨252, 253, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp62_1 :
    ltS1baa1ba_boxOk 62 ⟨253, 254, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp62_2 :
    ltS1baa1ba_boxOk 62 ⟨127, 128, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp62_3 :
    ltS1baa1ba_boxOk 62 ⟨128, 129, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp62_4 :
    ltS1baa1ba_boxOk 62 ⟨129, 130, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp62_5 :
    ltS1baa1ba_boxOk 62 ⟨130, 131, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp62_6 :
    ltS1baa1ba_boxOk 62 ⟨131, 132, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp62_7 :
    ltS1baa1ba_boxOk 62 ⟨132, 133, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp62_8 :
    ltS1baa1ba_boxOk 62 ⟨133, 134, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp62_9 :
    ltS1baa1ba_boxOk 62 ⟨67, 68, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp62_10 :
    ltS1baa1ba_boxOk 62 ⟨68, 69, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp62_11 :
    ltS1baa1ba_boxOk 62 ⟨69, 70, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp62_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      62 70 1 63 1 ltS1baa1ba_sp62_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp62_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp62_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp62_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp62_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp62_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp62_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp62_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp62_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp62_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp62_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp62_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp62_11 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1ba_sp64_0 :
    ltS1baa1ba_boxOk 64 ⟨260, 261, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp64_1 :
    ltS1baa1ba_boxOk 64 ⟨261, 262, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp64_2 :
    ltS1baa1ba_boxOk 64 ⟨131, 132, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp64_3 :
    ltS1baa1ba_boxOk 64 ⟨132, 133, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp64_4 :
    ltS1baa1ba_boxOk 64 ⟨133, 134, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp64_5 :
    ltS1baa1ba_boxOk 64 ⟨134, 135, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp64_6 :
    ltS1baa1ba_boxOk 64 ⟨135, 136, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp64_7 :
    ltS1baa1ba_boxOk 64 ⟨136, 137, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp64_8 :
    ltS1baa1ba_boxOk 64 ⟨137, 138, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp64_9 :
    ltS1baa1ba_boxOk 64 ⟨69, 70, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp64_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      64 70 1 65 1 ltS1baa1ba_sp64_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp64_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp64_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp64_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp64_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp64_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp64_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp64_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp64_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp64_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp64_9 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1ba_sp66_0 :
    ltS1baa1ba_boxOk 66 ⟨536, 539, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp66_1 :
    ltS1baa1ba_boxOk 66 ⟨539, 542, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp66_2 :
    ltS1baa1ba_boxOk 66 ⟨542, 545, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp66_3 :
    ltS1baa1ba_boxOk 66 ⟨545, 548, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp66_4 :
    ltS1baa1ba_boxOk 66 ⟨548, 551, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp66_5 :
    ltS1baa1ba_boxOk 66 ⟨551, 554, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp66_6 :
    ltS1baa1ba_boxOk 66 ⟨277, 280, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp66_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      66 70 1 67 1 ltS1baa1ba_sp66_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp66_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp66_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp66_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp66_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp66_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp66_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp66_6 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1ba_sp68_0 :
    ltS1baa1ba_boxOk 68 ⟨276, 277, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp68_1 :
    ltS1baa1ba_boxOk 68 ⟨277, 278, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp68_2 :
    ltS1baa1ba_boxOk 68 ⟨278, 279, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp68_3 :
    ltS1baa1ba_boxOk 68 ⟨279, 280, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp68_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      68 70 1 69 1 ltS1baa1ba_sp68_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp68_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp68_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp68_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp68_3 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1ba_sp_all_ok :
    (List.range ltS1baa1ba_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
        ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
        ℓ 70 1 ((ℓ + 1 : ℕ) : ℤ) 1 (ltS1baa1ba_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact ltS1baa1ba_sp2_ok
  | 1 => exact ltS1baa1ba_sp4_ok
  | 2 => exact ltS1baa1ba_sp6_ok
  | 3 => exact ltS1baa1ba_sp8_ok
  | 4 => exact ltS1baa1ba_sp10_ok
  | 5 => exact ltS1baa1ba_sp12_ok
  | 6 => exact ltS1baa1ba_sp14_ok
  | 7 => exact ltS1baa1ba_sp16_ok
  | 8 => exact ltS1baa1ba_sp18_ok
  | 9 => exact ltS1baa1ba_sp20_ok
  | 10 => exact ltS1baa1ba_sp22_ok
  | 11 => exact ltS1baa1ba_sp24_ok
  | 12 => exact ltS1baa1ba_sp26_ok
  | 13 => exact ltS1baa1ba_sp28_ok
  | 14 => exact ltS1baa1ba_sp30_ok
  | 15 => exact ltS1baa1ba_sp32_ok
  | 16 => exact ltS1baa1ba_sp34_ok
  | 17 => exact ltS1baa1ba_sp36_ok
  | 18 => exact ltS1baa1ba_sp38_ok
  | 19 => exact ltS1baa1ba_sp40_ok
  | 20 => exact ltS1baa1ba_sp42_ok
  | 21 => exact ltS1baa1ba_sp44_ok
  | 22 => exact ltS1baa1ba_sp46_ok
  | 23 => exact ltS1baa1ba_sp48_ok
  | 24 => exact ltS1baa1ba_sp50_ok
  | 25 => exact ltS1baa1ba_sp52_ok
  | 26 => exact ltS1baa1ba_sp54_ok
  | 27 => exact ltS1baa1ba_sp56_ok
  | 28 => exact ltS1baa1ba_sp58_ok
  | 29 => exact ltS1baa1ba_sp60_ok
  | 30 => exact ltS1baa1ba_sp62_ok
  | 31 => exact ltS1baa1ba_sp64_ok
  | 32 => exact ltS1baa1ba_sp66_ok
  | 33 => exact ltS1baa1ba_sp68_ok
  | _ + 34 => simp [ltS1baa1ba_spinSpins] at hidx

theorem ltS1baa1ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (32114 : ℝ) / 64000 ≤ ds) (hs1 : ds ≤ (32117 : ℝ) / 64000)
    (he0 : (109 : ℝ) / 100 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  ltS1baa1ba_excluded_of_spins ltS1baa1ba_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
