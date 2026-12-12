/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS61Core

/-!
# Single Spin Chunk 8 for `[0.51530, 0.51560] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..24]` for `ltS61` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS61_sp20_0 :
    ltS61_boxOk 20 ⟨336, 337, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_1 :
    ltS61_boxOk 20 ⟨337, 338, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_2 :
    ltS61_boxOk 20 ⟨338, 339, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_3 :
    ltS61_boxOk 20 ⟨339, 340, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_4 :
    ltS61_boxOk 20 ⟨340, 341, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_5 :
    ltS61_boxOk 20 ⟨341, 342, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_6 :
    ltS61_boxOk 20 ⟨171, 172, 8, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_7 :
    ltS61_boxOk 20 ⟨172, 173, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_8 :
    ltS61_boxOk 20 ⟨173, 174, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_9 :
    ltS61_boxOk 20 ⟨174, 175, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_10 :
    ltS61_boxOk 20 ⟨175, 176, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_11 :
    ltS61_boxOk 20 ⟨176, 177, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_12 :
    ltS61_boxOk 20 ⟨177, 178, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_13 :
    ltS61_boxOk 20 ⟨178, 179, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_14 :
    ltS61_boxOk 20 ⟨179, 180, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_15 :
    ltS61_boxOk 20 ⟨180, 181, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_16 :
    ltS61_boxOk 20 ⟨181, 182, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_17 :
    ltS61_boxOk 20 ⟨182, 183, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_18 :
    ltS61_boxOk 20 ⟨183, 184, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_19 :
    ltS61_boxOk 20 ⟨184, 185, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_20 :
    ltS61_boxOk 20 ⟨185, 186, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_21 :
    ltS61_boxOk 20 ⟨93, 94, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_22 :
    ltS61_boxOk 20 ⟨94, 95, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_23 :
    ltS61_boxOk 20 ⟨95, 96, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_24 :
    ltS61_boxOk 20 ⟨96, 97, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_25 :
    ltS61_boxOk 20 ⟨97, 98, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_26 :
    ltS61_boxOk 20 ⟨98, 99, 4, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_27 :
    ltS61_boxOk 20 ⟨99, 100, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_28 :
    ltS61_boxOk 20 ⟨100, 101, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_29 :
    ltS61_boxOk 20 ⟨101, 102, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_30 :
    ltS61_boxOk 20 ⟨102, 103, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_31 :
    ltS61_boxOk 20 ⟨103, 104, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_32 :
    ltS61_boxOk 20 ⟨104, 105, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_33 :
    ltS61_boxOk 20 ⟨105, 106, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_34 :
    ltS61_boxOk 20 ⟨106, 107, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_35 :
    ltS61_boxOk 20 ⟨107, 109, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_36 :
    ltS61_boxOk 20 ⟨109, 111, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_37 :
    ltS61_boxOk 20 ⟨111, 113, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_38 :
    ltS61_boxOk 20 ⟨113, 115, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_39 :
    ltS61_boxOk 20 ⟨115, 117, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_40 :
    ltS61_boxOk 20 ⟨117, 119, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_41 :
    ltS61_boxOk 20 ⟨119, 121, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_42 :
    ltS61_boxOk 20 ⟨121, 123, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_43 :
    ltS61_boxOk 20 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_44 :
    ltS61_boxOk 20 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_45 :
    ltS61_boxOk 20 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_46 :
    ltS61_boxOk 20 ⟨129, 131, 4, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_47 :
    ltS61_boxOk 20 ⟨131, 135, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_48 :
    ltS61_boxOk 20 ⟨135, 139, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_49 :
    ltS61_boxOk 20 ⟨139, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_50 :
    ltS61_boxOk 20 ⟨143, 147, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_51 :
    ltS61_boxOk 20 ⟨147, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_52 :
    ltS61_boxOk 20 ⟨151, 155, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_53 :
    ltS61_boxOk 20 ⟨155, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_54 :
    ltS61_boxOk 20 ⟨159, 163, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_55 :
    ltS61_boxOk 20 ⟨163, 167, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_56 :
    ltS61_boxOk 20 ⟨167, 171, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_57 :
    ltS61_boxOk 20 ⟨171, 175, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_58 :
    ltS61_boxOk 20 ⟨175, 179, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_59 :
    ltS61_boxOk 20 ⟨179, 183, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_60 :
    ltS61_boxOk 20 ⟨183, 191, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_61 :
    ltS61_boxOk 20 ⟨191, 199, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_62 :
    ltS61_boxOk 20 ⟨199, 207, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_63 :
    ltS61_boxOk 20 ⟨207, 215, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_64 :
    ltS61_boxOk 20 ⟨215, 223, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_65 :
    ltS61_boxOk 20 ⟨223, 231, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp20_66 :
    ltS61_boxOk 20 ⟨231, 240, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS61_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      20 60 1 21 1 ltS61_sp20_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp20_66 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS61_sp22_0 :
    ltS61_boxOk 22 ⟨368, 369, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_1 :
    ltS61_boxOk 22 ⟨369, 370, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_2 :
    ltS61_boxOk 22 ⟨185, 186, 8, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_3 :
    ltS61_boxOk 22 ⟨186, 187, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_4 :
    ltS61_boxOk 22 ⟨187, 188, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_5 :
    ltS61_boxOk 22 ⟨188, 189, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_6 :
    ltS61_boxOk 22 ⟨189, 190, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_7 :
    ltS61_boxOk 22 ⟨190, 191, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_8 :
    ltS61_boxOk 22 ⟨191, 192, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_9 :
    ltS61_boxOk 22 ⟨192, 193, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_10 :
    ltS61_boxOk 22 ⟨193, 194, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_11 :
    ltS61_boxOk 22 ⟨194, 195, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_12 :
    ltS61_boxOk 22 ⟨195, 196, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_13 :
    ltS61_boxOk 22 ⟨196, 197, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_14 :
    ltS61_boxOk 22 ⟨197, 198, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_15 :
    ltS61_boxOk 22 ⟨198, 199, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_16 :
    ltS61_boxOk 22 ⟨199, 201, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_17 :
    ltS61_boxOk 22 ⟨201, 203, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_18 :
    ltS61_boxOk 22 ⟨203, 205, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_19 :
    ltS61_boxOk 22 ⟨205, 207, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_20 :
    ltS61_boxOk 22 ⟨207, 209, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_21 :
    ltS61_boxOk 22 ⟨209, 211, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_22 :
    ltS61_boxOk 22 ⟨211, 213, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_23 :
    ltS61_boxOk 22 ⟨213, 215, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_24 :
    ltS61_boxOk 22 ⟨215, 217, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_25 :
    ltS61_boxOk 22 ⟨217, 219, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_26 :
    ltS61_boxOk 22 ⟨219, 221, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_27 :
    ltS61_boxOk 22 ⟨221, 223, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_28 :
    ltS61_boxOk 22 ⟨223, 225, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_29 :
    ltS61_boxOk 22 ⟨225, 229, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_30 :
    ltS61_boxOk 22 ⟨229, 233, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_31 :
    ltS61_boxOk 22 ⟨233, 237, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_32 :
    ltS61_boxOk 22 ⟨237, 241, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_33 :
    ltS61_boxOk 22 ⟨241, 245, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_34 :
    ltS61_boxOk 22 ⟨245, 249, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_35 :
    ltS61_boxOk 22 ⟨249, 253, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_36 :
    ltS61_boxOk 22 ⟨253, 257, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_37 :
    ltS61_boxOk 22 ⟨257, 261, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_38 :
    ltS61_boxOk 22 ⟨261, 265, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_39 :
    ltS61_boxOk 22 ⟨265, 269, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_40 :
    ltS61_boxOk 22 ⟨269, 273, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_41 :
    ltS61_boxOk 22 ⟨273, 277, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_42 :
    ltS61_boxOk 22 ⟨277, 285, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_43 :
    ltS61_boxOk 22 ⟨285, 293, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_44 :
    ltS61_boxOk 22 ⟨293, 301, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_45 :
    ltS61_boxOk 22 ⟨301, 309, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_46 :
    ltS61_boxOk 22 ⟨309, 317, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_47 :
    ltS61_boxOk 22 ⟨317, 325, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_48 :
    ltS61_boxOk 22 ⟨325, 333, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_49 :
    ltS61_boxOk 22 ⟨333, 341, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_50 :
    ltS61_boxOk 22 ⟨341, 349, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_51 :
    ltS61_boxOk 22 ⟨349, 357, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_52 :
    ltS61_boxOk 22 ⟨357, 365, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_53 :
    ltS61_boxOk 22 ⟨365, 373, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_54 :
    ltS61_boxOk 22 ⟨373, 389, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_55 :
    ltS61_boxOk 22 ⟨389, 405, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_56 :
    ltS61_boxOk 22 ⟨405, 421, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_57 :
    ltS61_boxOk 22 ⟨421, 437, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_58 :
    ltS61_boxOk 22 ⟨437, 453, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_59 :
    ltS61_boxOk 22 ⟨906, 933, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp22_60 :
    ltS61_boxOk 22 ⟨933, 960, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS61_sp22_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      22 60 1 23 1 ltS61_sp22_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp22_60 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS61_sp24_0 :
    ltS61_boxOk 24 ⟨200, 201, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_1 :
    ltS61_boxOk 24 ⟨201, 202, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_2 :
    ltS61_boxOk 24 ⟨202, 203, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_3 :
    ltS61_boxOk 24 ⟨203, 204, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_4 :
    ltS61_boxOk 24 ⟨204, 205, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_5 :
    ltS61_boxOk 24 ⟨205, 206, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_6 :
    ltS61_boxOk 24 ⟨206, 207, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_7 :
    ltS61_boxOk 24 ⟨207, 208, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_8 :
    ltS61_boxOk 24 ⟨208, 209, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_9 :
    ltS61_boxOk 24 ⟨209, 210, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_10 :
    ltS61_boxOk 24 ⟨210, 211, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_11 :
    ltS61_boxOk 24 ⟨211, 212, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_12 :
    ltS61_boxOk 24 ⟨106, 107, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_13 :
    ltS61_boxOk 24 ⟨107, 108, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_14 :
    ltS61_boxOk 24 ⟨108, 109, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_15 :
    ltS61_boxOk 24 ⟨109, 110, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_16 :
    ltS61_boxOk 24 ⟨110, 111, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_17 :
    ltS61_boxOk 24 ⟨111, 112, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_18 :
    ltS61_boxOk 24 ⟨112, 113, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_19 :
    ltS61_boxOk 24 ⟨113, 114, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_20 :
    ltS61_boxOk 24 ⟨114, 115, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_21 :
    ltS61_boxOk 24 ⟨115, 116, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_22 :
    ltS61_boxOk 24 ⟨116, 117, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_23 :
    ltS61_boxOk 24 ⟨117, 118, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_24 :
    ltS61_boxOk 24 ⟨118, 119, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_25 :
    ltS61_boxOk 24 ⟨119, 121, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_26 :
    ltS61_boxOk 24 ⟨121, 123, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_27 :
    ltS61_boxOk 24 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_28 :
    ltS61_boxOk 24 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_29 :
    ltS61_boxOk 24 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_30 :
    ltS61_boxOk 24 ⟨129, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_31 :
    ltS61_boxOk 24 ⟨131, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_32 :
    ltS61_boxOk 24 ⟨133, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_33 :
    ltS61_boxOk 24 ⟨135, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_34 :
    ltS61_boxOk 24 ⟨137, 139, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_35 :
    ltS61_boxOk 24 ⟨139, 141, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_36 :
    ltS61_boxOk 24 ⟨141, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_37 :
    ltS61_boxOk 24 ⟨143, 147, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_38 :
    ltS61_boxOk 24 ⟨147, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_39 :
    ltS61_boxOk 24 ⟨151, 155, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_40 :
    ltS61_boxOk 24 ⟨155, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_41 :
    ltS61_boxOk 24 ⟨159, 163, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_42 :
    ltS61_boxOk 24 ⟨163, 167, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_43 :
    ltS61_boxOk 24 ⟨167, 171, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_44 :
    ltS61_boxOk 24 ⟨171, 175, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_45 :
    ltS61_boxOk 24 ⟨175, 179, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_46 :
    ltS61_boxOk 24 ⟨179, 183, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_47 :
    ltS61_boxOk 24 ⟨183, 187, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_48 :
    ltS61_boxOk 24 ⟨187, 191, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_49 :
    ltS61_boxOk 24 ⟨191, 199, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_50 :
    ltS61_boxOk 24 ⟨199, 207, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_51 :
    ltS61_boxOk 24 ⟨207, 215, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_52 :
    ltS61_boxOk 24 ⟨215, 223, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_53 :
    ltS61_boxOk 24 ⟨223, 231, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp24_54 :
    ltS61_boxOk 24 ⟨231, 240, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS61_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      24 60 1 25 1 ltS61_sp24_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp24_54 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
