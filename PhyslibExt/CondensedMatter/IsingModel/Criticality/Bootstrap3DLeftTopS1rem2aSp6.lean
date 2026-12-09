/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2aCore

/-!
# Single Spin Chunk 6 for `[0.502625, 0.5028125] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..42]` for `ltS1rem2a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2a_sp18_0 :
    ltS1rem2a_boxOk 18 ⟨152, 153, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_1 :
    ltS1rem2a_boxOk 18 ⟨153, 154, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_2 :
    ltS1rem2a_boxOk 18 ⟨154, 155, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_3 :
    ltS1rem2a_boxOk 18 ⟨155, 156, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_4 :
    ltS1rem2a_boxOk 18 ⟨78, 79, 4, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_5 :
    ltS1rem2a_boxOk 18 ⟨79, 80, 4, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_6 :
    ltS1rem2a_boxOk 18 ⟨80, 81, 4, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_7 :
    ltS1rem2a_boxOk 18 ⟨81, 82, 4, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_8 :
    ltS1rem2a_boxOk 18 ⟨82, 83, 4, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_9 :
    ltS1rem2a_boxOk 18 ⟨83, 84, 4, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_10 :
    ltS1rem2a_boxOk 18 ⟨84, 85, 4, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_11 :
    ltS1rem2a_boxOk 18 ⟨85, 86, 4, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_12 :
    ltS1rem2a_boxOk 18 ⟨86, 87, 4, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_13 :
    ltS1rem2a_boxOk 18 ⟨87, 89, 4, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_14 :
    ltS1rem2a_boxOk 18 ⟨89, 91, 4, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_15 :
    ltS1rem2a_boxOk 18 ⟨91, 93, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_16 :
    ltS1rem2a_boxOk 18 ⟨93, 95, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_17 :
    ltS1rem2a_boxOk 18 ⟨95, 97, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_18 :
    ltS1rem2a_boxOk 18 ⟨97, 99, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_19 :
    ltS1rem2a_boxOk 18 ⟨99, 101, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_20 :
    ltS1rem2a_boxOk 18 ⟨101, 103, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_21 :
    ltS1rem2a_boxOk 18 ⟨103, 105, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_22 :
    ltS1rem2a_boxOk 18 ⟨105, 107, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_23 :
    ltS1rem2a_boxOk 18 ⟨107, 111, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_24 :
    ltS1rem2a_boxOk 18 ⟨111, 115, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_25 :
    ltS1rem2a_boxOk 18 ⟨115, 119, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_26 :
    ltS1rem2a_boxOk 18 ⟨119, 123, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_27 :
    ltS1rem2a_boxOk 18 ⟨123, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_28 :
    ltS1rem2a_boxOk 18 ⟨127, 131, 4, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_29 :
    ltS1rem2a_boxOk 18 ⟨131, 135, 4, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_30 :
    ltS1rem2a_boxOk 18 ⟨135, 139, 4, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_31 :
    ltS1rem2a_boxOk 18 ⟨139, 143, 4, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_32 :
    ltS1rem2a_boxOk 18 ⟨143, 151, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_33 :
    ltS1rem2a_boxOk 18 ⟨151, 159, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_34 :
    ltS1rem2a_boxOk 18 ⟨159, 167, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_35 :
    ltS1rem2a_boxOk 18 ⟨167, 175, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_36 :
    ltS1rem2a_boxOk 18 ⟨175, 183, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_37 :
    ltS1rem2a_boxOk 18 ⟨183, 191, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_38 :
    ltS1rem2a_boxOk 18 ⟨191, 199, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_39 :
    ltS1rem2a_boxOk 18 ⟨199, 207, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_40 :
    ltS1rem2a_boxOk 18 ⟨207, 215, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_41 :
    ltS1rem2a_boxOk 18 ⟨215, 231, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp18_42 :
    ltS1rem2a_boxOk 18 ⟨231, 240, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      18 60 1 19 1 ltS1rem2a_sp18_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp18_42 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp20_0 :
    ltS1rem2a_boxOk 20 ⟨168, 169, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_1 :
    ltS1rem2a_boxOk 20 ⟨169, 171, 8, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_2 :
    ltS1rem2a_boxOk 20 ⟨171, 173, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_3 :
    ltS1rem2a_boxOk 20 ⟨173, 175, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_4 :
    ltS1rem2a_boxOk 20 ⟨175, 177, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_5 :
    ltS1rem2a_boxOk 20 ⟨177, 179, 8, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_6 :
    ltS1rem2a_boxOk 20 ⟨179, 181, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_7 :
    ltS1rem2a_boxOk 20 ⟨181, 183, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_8 :
    ltS1rem2a_boxOk 20 ⟨183, 185, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_9 :
    ltS1rem2a_boxOk 20 ⟨185, 189, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_10 :
    ltS1rem2a_boxOk 20 ⟨189, 193, 8, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_11 :
    ltS1rem2a_boxOk 20 ⟨193, 197, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_12 :
    ltS1rem2a_boxOk 20 ⟨197, 201, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_13 :
    ltS1rem2a_boxOk 20 ⟨201, 205, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_14 :
    ltS1rem2a_boxOk 20 ⟨205, 209, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_15 :
    ltS1rem2a_boxOk 20 ⟨209, 213, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_16 :
    ltS1rem2a_boxOk 20 ⟨213, 217, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_17 :
    ltS1rem2a_boxOk 20 ⟨217, 221, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_18 :
    ltS1rem2a_boxOk 20 ⟨221, 225, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_19 :
    ltS1rem2a_boxOk 20 ⟨225, 233, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_20 :
    ltS1rem2a_boxOk 20 ⟨233, 241, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_21 :
    ltS1rem2a_boxOk 20 ⟨241, 249, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_22 :
    ltS1rem2a_boxOk 20 ⟨249, 257, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_23 :
    ltS1rem2a_boxOk 20 ⟨257, 265, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_24 :
    ltS1rem2a_boxOk 20 ⟨265, 273, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_25 :
    ltS1rem2a_boxOk 20 ⟨273, 281, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_26 :
    ltS1rem2a_boxOk 20 ⟨281, 289, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_27 :
    ltS1rem2a_boxOk 20 ⟨289, 297, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_28 :
    ltS1rem2a_boxOk 20 ⟨297, 313, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_29 :
    ltS1rem2a_boxOk 20 ⟨313, 329, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_30 :
    ltS1rem2a_boxOk 20 ⟨329, 345, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_31 :
    ltS1rem2a_boxOk 20 ⟨345, 361, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_32 :
    ltS1rem2a_boxOk 20 ⟨361, 377, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_33 :
    ltS1rem2a_boxOk 20 ⟨377, 393, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_34 :
    ltS1rem2a_boxOk 20 ⟨393, 409, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_35 :
    ltS1rem2a_boxOk 20 ⟨409, 425, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_36 :
    ltS1rem2a_boxOk 20 ⟨425, 441, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_37 :
    ltS1rem2a_boxOk 20 ⟨441, 473, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp20_38 :
    ltS1rem2a_boxOk 20 ⟨473, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      20 60 1 21 1 ltS1rem2a_sp20_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp20_38 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp22_0 :
    ltS1rem2a_boxOk 22 ⟨92, 93, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_1 :
    ltS1rem2a_boxOk 22 ⟨93, 94, 4, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_2 :
    ltS1rem2a_boxOk 22 ⟨94, 95, 4, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_3 :
    ltS1rem2a_boxOk 22 ⟨95, 96, 4, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_4 :
    ltS1rem2a_boxOk 22 ⟨96, 97, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_5 :
    ltS1rem2a_boxOk 22 ⟨97, 98, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_6 :
    ltS1rem2a_boxOk 22 ⟨49, 50, 2, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_7 :
    ltS1rem2a_boxOk 22 ⟨50, 51, 2, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_8 :
    ltS1rem2a_boxOk 22 ⟨51, 52, 2, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_9 :
    ltS1rem2a_boxOk 22 ⟨52, 53, 2, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_10 :
    ltS1rem2a_boxOk 22 ⟨53, 54, 2, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_11 :
    ltS1rem2a_boxOk 22 ⟨54, 55, 2, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_12 :
    ltS1rem2a_boxOk 22 ⟨55, 56, 2, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_13 :
    ltS1rem2a_boxOk 22 ⟨56, 57, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_14 :
    ltS1rem2a_boxOk 22 ⟨57, 58, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_15 :
    ltS1rem2a_boxOk 22 ⟨29, 30, 1, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_16 :
    ltS1rem2a_boxOk 22 ⟨30, 31, 1, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_17 :
    ltS1rem2a_boxOk 22 ⟨31, 32, 1, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_18 :
    ltS1rem2a_boxOk 22 ⟨32, 33, 1, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_19 :
    ltS1rem2a_boxOk 22 ⟨33, 34, 1, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_20 :
    ltS1rem2a_boxOk 22 ⟨34, 35, 1, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_21 :
    ltS1rem2a_boxOk 22 ⟨35, 36, 1, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_22 :
    ltS1rem2a_boxOk 22 ⟨36, 37, 1, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_23 :
    ltS1rem2a_boxOk 22 ⟨37, 38, 1, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_24 :
    ltS1rem2a_boxOk 22 ⟨38, 40, 1, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_25 :
    ltS1rem2a_boxOk 22 ⟨40, 42, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_26 :
    ltS1rem2a_boxOk 22 ⟨42, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_27 :
    ltS1rem2a_boxOk 22 ⟨44, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_28 :
    ltS1rem2a_boxOk 22 ⟨46, 48, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_29 :
    ltS1rem2a_boxOk 22 ⟨48, 50, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_30 :
    ltS1rem2a_boxOk 22 ⟨50, 52, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_31 :
    ltS1rem2a_boxOk 22 ⟨52, 54, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_32 :
    ltS1rem2a_boxOk 22 ⟨54, 56, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp22_33 :
    ltS1rem2a_boxOk 22 ⟨56, 60, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp22_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      22 60 1 23 1 ltS1rem2a_sp22_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp22_33 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp24_0 :
    ltS1rem2a_boxOk 24 ⟨100, 101, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_1 :
    ltS1rem2a_boxOk 24 ⟨101, 102, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_2 :
    ltS1rem2a_boxOk 24 ⟨102, 103, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_3 :
    ltS1rem2a_boxOk 24 ⟨103, 104, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_4 :
    ltS1rem2a_boxOk 24 ⟨52, 53, 2, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_5 :
    ltS1rem2a_boxOk 24 ⟨53, 54, 2, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_6 :
    ltS1rem2a_boxOk 24 ⟨54, 55, 2, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_7 :
    ltS1rem2a_boxOk 24 ⟨55, 56, 2, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_8 :
    ltS1rem2a_boxOk 24 ⟨56, 57, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_9 :
    ltS1rem2a_boxOk 24 ⟨57, 58, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_10 :
    ltS1rem2a_boxOk 24 ⟨58, 59, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_11 :
    ltS1rem2a_boxOk 24 ⟨59, 60, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_12 :
    ltS1rem2a_boxOk 24 ⟨60, 61, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_13 :
    ltS1rem2a_boxOk 24 ⟨61, 63, 2, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_14 :
    ltS1rem2a_boxOk 24 ⟨63, 65, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_15 :
    ltS1rem2a_boxOk 24 ⟨65, 67, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_16 :
    ltS1rem2a_boxOk 24 ⟨67, 69, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_17 :
    ltS1rem2a_boxOk 24 ⟨69, 71, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_18 :
    ltS1rem2a_boxOk 24 ⟨71, 73, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_19 :
    ltS1rem2a_boxOk 24 ⟨73, 75, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_20 :
    ltS1rem2a_boxOk 24 ⟨75, 77, 2, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_21 :
    ltS1rem2a_boxOk 24 ⟨77, 79, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_22 :
    ltS1rem2a_boxOk 24 ⟨79, 83, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_23 :
    ltS1rem2a_boxOk 24 ⟨83, 87, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_24 :
    ltS1rem2a_boxOk 24 ⟨87, 91, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_25 :
    ltS1rem2a_boxOk 24 ⟨91, 95, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_26 :
    ltS1rem2a_boxOk 24 ⟨95, 99, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_27 :
    ltS1rem2a_boxOk 24 ⟨99, 103, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_28 :
    ltS1rem2a_boxOk 24 ⟨103, 107, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_29 :
    ltS1rem2a_boxOk 24 ⟨107, 111, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_30 :
    ltS1rem2a_boxOk 24 ⟨111, 119, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp24_31 :
    ltS1rem2a_boxOk 24 ⟨119, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      24 60 1 25 1 ltS1rem2a_sp24_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp24_31 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp26_0 :
    ltS1rem2a_boxOk 26 ⟨108, 109, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_1 :
    ltS1rem2a_boxOk 26 ⟨109, 110, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_2 :
    ltS1rem2a_boxOk 26 ⟨110, 111, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_3 :
    ltS1rem2a_boxOk 26 ⟨111, 113, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_4 :
    ltS1rem2a_boxOk 26 ⟨113, 115, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_5 :
    ltS1rem2a_boxOk 26 ⟨115, 117, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_6 :
    ltS1rem2a_boxOk 26 ⟨117, 119, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_7 :
    ltS1rem2a_boxOk 26 ⟨119, 121, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_8 :
    ltS1rem2a_boxOk 26 ⟨121, 123, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_9 :
    ltS1rem2a_boxOk 26 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_10 :
    ltS1rem2a_boxOk 26 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_11 :
    ltS1rem2a_boxOk 26 ⟨127, 131, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_12 :
    ltS1rem2a_boxOk 26 ⟨131, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_13 :
    ltS1rem2a_boxOk 26 ⟨135, 139, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_14 :
    ltS1rem2a_boxOk 26 ⟨139, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_15 :
    ltS1rem2a_boxOk 26 ⟨143, 147, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_16 :
    ltS1rem2a_boxOk 26 ⟨147, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_17 :
    ltS1rem2a_boxOk 26 ⟨151, 155, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_18 :
    ltS1rem2a_boxOk 26 ⟨155, 159, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_19 :
    ltS1rem2a_boxOk 26 ⟨159, 163, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_20 :
    ltS1rem2a_boxOk 26 ⟨163, 171, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_21 :
    ltS1rem2a_boxOk 26 ⟨171, 179, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_22 :
    ltS1rem2a_boxOk 26 ⟨179, 187, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_23 :
    ltS1rem2a_boxOk 26 ⟨187, 195, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_24 :
    ltS1rem2a_boxOk 26 ⟨195, 203, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_25 :
    ltS1rem2a_boxOk 26 ⟨203, 211, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_26 :
    ltS1rem2a_boxOk 26 ⟨211, 219, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_27 :
    ltS1rem2a_boxOk 26 ⟨219, 227, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp26_28 :
    ltS1rem2a_boxOk 26 ⟨227, 240, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      26 60 1 27 1 ltS1rem2a_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp26_28 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp28_0 :
    ltS1rem2a_boxOk 28 ⟨116, 117, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_1 :
    ltS1rem2a_boxOk 28 ⟨117, 119, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_2 :
    ltS1rem2a_boxOk 28 ⟨119, 121, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_3 :
    ltS1rem2a_boxOk 28 ⟨121, 123, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_4 :
    ltS1rem2a_boxOk 28 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_5 :
    ltS1rem2a_boxOk 28 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_6 :
    ltS1rem2a_boxOk 28 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_7 :
    ltS1rem2a_boxOk 28 ⟨129, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_8 :
    ltS1rem2a_boxOk 28 ⟨131, 135, 4, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_9 :
    ltS1rem2a_boxOk 28 ⟨135, 139, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_10 :
    ltS1rem2a_boxOk 28 ⟨139, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_11 :
    ltS1rem2a_boxOk 28 ⟨143, 147, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_12 :
    ltS1rem2a_boxOk 28 ⟨147, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_13 :
    ltS1rem2a_boxOk 28 ⟨151, 155, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_14 :
    ltS1rem2a_boxOk 28 ⟨155, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_15 :
    ltS1rem2a_boxOk 28 ⟨159, 163, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_16 :
    ltS1rem2a_boxOk 28 ⟨163, 167, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_17 :
    ltS1rem2a_boxOk 28 ⟨167, 175, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_18 :
    ltS1rem2a_boxOk 28 ⟨175, 183, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_19 :
    ltS1rem2a_boxOk 28 ⟨183, 191, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_20 :
    ltS1rem2a_boxOk 28 ⟨191, 199, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_21 :
    ltS1rem2a_boxOk 28 ⟨199, 207, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_22 :
    ltS1rem2a_boxOk 28 ⟨207, 215, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_23 :
    ltS1rem2a_boxOk 28 ⟨215, 223, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_24 :
    ltS1rem2a_boxOk 28 ⟨223, 231, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp28_25 :
    ltS1rem2a_boxOk 28 ⟨231, 240, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp28_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      28 60 1 29 1 ltS1rem2a_sp28_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp28_25 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp30_0 :
    ltS1rem2a_boxOk 30 ⟨62, 63, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_1 :
    ltS1rem2a_boxOk 30 ⟨63, 64, 2, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_2 :
    ltS1rem2a_boxOk 30 ⟨64, 65, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_3 :
    ltS1rem2a_boxOk 30 ⟨65, 66, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_4 :
    ltS1rem2a_boxOk 30 ⟨66, 67, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_5 :
    ltS1rem2a_boxOk 30 ⟨67, 68, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_6 :
    ltS1rem2a_boxOk 30 ⟨68, 69, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_7 :
    ltS1rem2a_boxOk 30 ⟨69, 71, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_8 :
    ltS1rem2a_boxOk 30 ⟨71, 73, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_9 :
    ltS1rem2a_boxOk 30 ⟨73, 75, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_10 :
    ltS1rem2a_boxOk 30 ⟨75, 77, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_11 :
    ltS1rem2a_boxOk 30 ⟨77, 79, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_12 :
    ltS1rem2a_boxOk 30 ⟨79, 81, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_13 :
    ltS1rem2a_boxOk 30 ⟨81, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_14 :
    ltS1rem2a_boxOk 30 ⟨83, 85, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_15 :
    ltS1rem2a_boxOk 30 ⟨85, 89, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_16 :
    ltS1rem2a_boxOk 30 ⟨89, 93, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_17 :
    ltS1rem2a_boxOk 30 ⟨93, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_18 :
    ltS1rem2a_boxOk 30 ⟨97, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_19 :
    ltS1rem2a_boxOk 30 ⟨101, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_20 :
    ltS1rem2a_boxOk 30 ⟨105, 109, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_21 :
    ltS1rem2a_boxOk 30 ⟨109, 113, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp30_22 :
    ltS1rem2a_boxOk 30 ⟨113, 120, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp30_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      30 60 1 31 1 ltS1rem2a_sp30_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp30_22 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp32_0 :
    ltS1rem2a_boxOk 32 ⟨66, 67, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_1 :
    ltS1rem2a_boxOk 32 ⟨67, 68, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_2 :
    ltS1rem2a_boxOk 32 ⟨68, 69, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_3 :
    ltS1rem2a_boxOk 32 ⟨69, 70, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_4 :
    ltS1rem2a_boxOk 32 ⟨70, 71, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_5 :
    ltS1rem2a_boxOk 32 ⟨71, 72, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_6 :
    ltS1rem2a_boxOk 32 ⟨36, 37, 1, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_7 :
    ltS1rem2a_boxOk 32 ⟨37, 38, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_8 :
    ltS1rem2a_boxOk 32 ⟨38, 39, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_9 :
    ltS1rem2a_boxOk 32 ⟨39, 40, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_10 :
    ltS1rem2a_boxOk 32 ⟨40, 41, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_11 :
    ltS1rem2a_boxOk 32 ⟨41, 42, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_12 :
    ltS1rem2a_boxOk 32 ⟨42, 43, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_13 :
    ltS1rem2a_boxOk 32 ⟨43, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_14 :
    ltS1rem2a_boxOk 32 ⟨44, 46, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_15 :
    ltS1rem2a_boxOk 32 ⟨46, 48, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_16 :
    ltS1rem2a_boxOk 32 ⟨48, 50, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_17 :
    ltS1rem2a_boxOk 32 ⟨50, 52, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_18 :
    ltS1rem2a_boxOk 32 ⟨52, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_19 :
    ltS1rem2a_boxOk 32 ⟨54, 56, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_20 :
    ltS1rem2a_boxOk 32 ⟨56, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp32_21 :
    ltS1rem2a_boxOk 32 ⟨58, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      32 60 1 33 1 ltS1rem2a_sp32_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp32_21 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp34_0 :
    ltS1rem2a_boxOk 34 ⟨70, 71, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_1 :
    ltS1rem2a_boxOk 34 ⟨71, 72, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_2 :
    ltS1rem2a_boxOk 34 ⟨72, 73, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_3 :
    ltS1rem2a_boxOk 34 ⟨73, 74, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_4 :
    ltS1rem2a_boxOk 34 ⟨74, 75, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_5 :
    ltS1rem2a_boxOk 34 ⟨75, 77, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_6 :
    ltS1rem2a_boxOk 34 ⟨77, 79, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_7 :
    ltS1rem2a_boxOk 34 ⟨79, 81, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_8 :
    ltS1rem2a_boxOk 34 ⟨81, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_9 :
    ltS1rem2a_boxOk 34 ⟨83, 85, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_10 :
    ltS1rem2a_boxOk 34 ⟨85, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_11 :
    ltS1rem2a_boxOk 34 ⟨87, 89, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_12 :
    ltS1rem2a_boxOk 34 ⟨89, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_13 :
    ltS1rem2a_boxOk 34 ⟨91, 95, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_14 :
    ltS1rem2a_boxOk 34 ⟨95, 99, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_15 :
    ltS1rem2a_boxOk 34 ⟨99, 103, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_16 :
    ltS1rem2a_boxOk 34 ⟨103, 107, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_17 :
    ltS1rem2a_boxOk 34 ⟨107, 111, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_18 :
    ltS1rem2a_boxOk 34 ⟨111, 115, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp34_19 :
    ltS1rem2a_boxOk 34 ⟨115, 120, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      34 60 1 35 1 ltS1rem2a_sp34_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp34_19 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp36_0 :
    ltS1rem2a_boxOk 36 ⟨74, 75, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_1 :
    ltS1rem2a_boxOk 36 ⟨75, 76, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_2 :
    ltS1rem2a_boxOk 36 ⟨76, 77, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_3 :
    ltS1rem2a_boxOk 36 ⟨77, 78, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_4 :
    ltS1rem2a_boxOk 36 ⟨39, 40, 1, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_5 :
    ltS1rem2a_boxOk 36 ⟨40, 41, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_6 :
    ltS1rem2a_boxOk 36 ⟨41, 42, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_7 :
    ltS1rem2a_boxOk 36 ⟨42, 43, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_8 :
    ltS1rem2a_boxOk 36 ⟨43, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_9 :
    ltS1rem2a_boxOk 36 ⟨44, 45, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_10 :
    ltS1rem2a_boxOk 36 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_11 :
    ltS1rem2a_boxOk 36 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_12 :
    ltS1rem2a_boxOk 36 ⟨47, 49, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_13 :
    ltS1rem2a_boxOk 36 ⟨49, 51, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_14 :
    ltS1rem2a_boxOk 36 ⟨51, 53, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_15 :
    ltS1rem2a_boxOk 36 ⟨53, 55, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_16 :
    ltS1rem2a_boxOk 36 ⟨55, 57, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp36_17 :
    ltS1rem2a_boxOk 36 ⟨57, 60, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp36_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      36 60 1 37 1 ltS1rem2a_sp36_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp36_17 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp38_0 :
    ltS1rem2a_boxOk 38 ⟨78, 79, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_1 :
    ltS1rem2a_boxOk 38 ⟨79, 80, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_2 :
    ltS1rem2a_boxOk 38 ⟨80, 81, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_3 :
    ltS1rem2a_boxOk 38 ⟨81, 83, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_4 :
    ltS1rem2a_boxOk 38 ⟨83, 85, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_5 :
    ltS1rem2a_boxOk 38 ⟨85, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_6 :
    ltS1rem2a_boxOk 38 ⟨87, 89, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_7 :
    ltS1rem2a_boxOk 38 ⟨89, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_8 :
    ltS1rem2a_boxOk 38 ⟨91, 93, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_9 :
    ltS1rem2a_boxOk 38 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_10 :
    ltS1rem2a_boxOk 38 ⟨95, 99, 2, 7, 7, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_11 :
    ltS1rem2a_boxOk 38 ⟨99, 103, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_12 :
    ltS1rem2a_boxOk 38 ⟨103, 107, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_13 :
    ltS1rem2a_boxOk 38 ⟨107, 111, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_14 :
    ltS1rem2a_boxOk 38 ⟨111, 115, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp38_15 :
    ltS1rem2a_boxOk 38 ⟨115, 120, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp38_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      38 60 1 39 1 ltS1rem2a_sp38_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp38_15 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp40_0 :
    ltS1rem2a_boxOk 40 ⟨82, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_1 :
    ltS1rem2a_boxOk 40 ⟨83, 84, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_2 :
    ltS1rem2a_boxOk 40 ⟨42, 43, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_3 :
    ltS1rem2a_boxOk 40 ⟨43, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_4 :
    ltS1rem2a_boxOk 40 ⟨44, 45, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_5 :
    ltS1rem2a_boxOk 40 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_6 :
    ltS1rem2a_boxOk 40 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_7 :
    ltS1rem2a_boxOk 40 ⟨47, 48, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_8 :
    ltS1rem2a_boxOk 40 ⟨48, 49, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_9 :
    ltS1rem2a_boxOk 40 ⟨49, 51, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_10 :
    ltS1rem2a_boxOk 40 ⟨51, 53, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_11 :
    ltS1rem2a_boxOk 40 ⟨53, 55, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_12 :
    ltS1rem2a_boxOk 40 ⟨55, 57, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp40_13 :
    ltS1rem2a_boxOk 40 ⟨57, 60, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp40_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      40 60 1 41 1 ltS1rem2a_sp40_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp40_13 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp42_0 :
    ltS1rem2a_boxOk 42 ⟨86, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_1 :
    ltS1rem2a_boxOk 42 ⟨87, 88, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_2 :
    ltS1rem2a_boxOk 42 ⟨44, 45, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_3 :
    ltS1rem2a_boxOk 42 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_4 :
    ltS1rem2a_boxOk 42 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_5 :
    ltS1rem2a_boxOk 42 ⟨47, 48, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_6 :
    ltS1rem2a_boxOk 42 ⟨48, 49, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_7 :
    ltS1rem2a_boxOk 42 ⟨49, 50, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_8 :
    ltS1rem2a_boxOk 42 ⟨50, 51, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_9 :
    ltS1rem2a_boxOk 42 ⟨51, 53, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_10 :
    ltS1rem2a_boxOk 42 ⟨53, 55, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_11 :
    ltS1rem2a_boxOk 42 ⟨55, 57, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_12 :
    ltS1rem2a_boxOk 42 ⟨114, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp42_13 :
    ltS1rem2a_boxOk 42 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp42_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      42 60 1 43 1 ltS1rem2a_sp42_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp42_13 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
