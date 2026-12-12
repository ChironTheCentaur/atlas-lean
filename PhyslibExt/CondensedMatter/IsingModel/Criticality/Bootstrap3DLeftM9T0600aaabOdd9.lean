/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0600aaabCore

/-!
# Mixed Odd Chunk 9 for `[0.515125,0.51525]x[1.394,1.39425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t06_00aaab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_00aaab_od9_0 :
    m9t06_00aaab_odBoxOk 9
      ⟨80, 81, 8, 38, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_1 :
    m9t06_00aaab_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_2 :
    m9t06_00aaab_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_3 :
    m9t06_00aaab_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_4 :
    m9t06_00aaab_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_5 :
    m9t06_00aaab_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_6 :
    m9t06_00aaab_odBoxOk 9
      ⟨168, 169, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_7 :
    m9t06_00aaab_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_8 :
    m9t06_00aaab_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_9 :
    m9t06_00aaab_odBoxOk 9
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_10 :
    m9t06_00aaab_odBoxOk 9
      ⟨341, 342, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_11 :
    m9t06_00aaab_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_12 :
    m9t06_00aaab_odBoxOk 9
      ⟨343, 344, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_13 :
    m9t06_00aaab_odBoxOk 9
      ⟨344, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_14 :
    m9t06_00aaab_odBoxOk 9
      ⟨345, 346, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_15 :
    m9t06_00aaab_odBoxOk 9
      ⟨173, 174, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_16 :
    m9t06_00aaab_odBoxOk 9
      ⟨174, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_17 :
    m9t06_00aaab_odBoxOk 9
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_18 :
    m9t06_00aaab_odBoxOk 9
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_19 :
    m9t06_00aaab_odBoxOk 9
      ⟨177, 179, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_20 :
    m9t06_00aaab_odBoxOk 9
      ⟨179, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_21 :
    m9t06_00aaab_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_22 :
    m9t06_00aaab_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_23 :
    m9t06_00aaab_odBoxOk 9
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_24 :
    m9t06_00aaab_odBoxOk 9
      ⟨187, 191, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_25 :
    m9t06_00aaab_odBoxOk 9
      ⟨191, 195, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_26 :
    m9t06_00aaab_odBoxOk 9
      ⟨195, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_27 :
    m9t06_00aaab_odBoxOk 9
      ⟨199, 203, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_28 :
    m9t06_00aaab_odBoxOk 9
      ⟨203, 207, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_29 :
    m9t06_00aaab_odBoxOk 9
      ⟨207, 211, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_30 :
    m9t06_00aaab_odBoxOk 9
      ⟨211, 215, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_31 :
    m9t06_00aaab_odBoxOk 9
      ⟨215, 219, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_32 :
    m9t06_00aaab_odBoxOk 9
      ⟨219, 223, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_33 :
    m9t06_00aaab_odBoxOk 9
      ⟨223, 231, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_34 :
    m9t06_00aaab_odBoxOk 9
      ⟨231, 239, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_35 :
    m9t06_00aaab_odBoxOk 9
      ⟨239, 247, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_36 :
    m9t06_00aaab_odBoxOk 9
      ⟨247, 255, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_37 :
    m9t06_00aaab_odBoxOk 9
      ⟨255, 263, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_38 :
    m9t06_00aaab_odBoxOk 9
      ⟨263, 271, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_39 :
    m9t06_00aaab_odBoxOk 9
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_40 :
    m9t06_00aaab_odBoxOk 9
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_41 :
    m9t06_00aaab_odBoxOk 9
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_42 :
    m9t06_00aaab_odBoxOk 9
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_43 :
    m9t06_00aaab_odBoxOk 9
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_44 :
    m9t06_00aaab_odBoxOk 9
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_45 :
    m9t06_00aaab_odBoxOk 9
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_46 :
    m9t06_00aaab_odBoxOk 9
      ⟨327, 335, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_47 :
    m9t06_00aaab_odBoxOk 9
      ⟨335, 343, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_48 :
    m9t06_00aaab_odBoxOk 9
      ⟨343, 351, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_49 :
    m9t06_00aaab_odBoxOk 9
      ⟨351, 359, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_50 :
    m9t06_00aaab_odBoxOk 9
      ⟨359, 375, 16, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_51 :
    m9t06_00aaab_odBoxOk 9
      ⟨375, 391, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_52 :
    m9t06_00aaab_odBoxOk 9
      ⟨391, 407, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_53 :
    m9t06_00aaab_odBoxOk 9
      ⟨407, 423, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_54 :
    m9t06_00aaab_odBoxOk 9
      ⟨423, 439, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_55 :
    m9t06_00aaab_odBoxOk 9
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_56 :
    m9t06_00aaab_odBoxOk 9
      ⟨455, 471, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_57 :
    m9t06_00aaab_odBoxOk 9
      ⟨471, 487, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_58 :
    m9t06_00aaab_odBoxOk 9
      ⟨487, 503, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_59 :
    m9t06_00aaab_odBoxOk 9
      ⟨503, 519, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_60 :
    m9t06_00aaab_odBoxOk 9
      ⟨519, 535, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_61 :
    m9t06_00aaab_odBoxOk 9
      ⟨535, 551, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_62 :
    m9t06_00aaab_odBoxOk 9
      ⟨551, 567, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_63 :
    m9t06_00aaab_odBoxOk 9
      ⟨567, 583, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_64 :
    m9t06_00aaab_odBoxOk 9
      ⟨583, 599, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_65 :
    m9t06_00aaab_odBoxOk 9
      ⟨599, 631, 16, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_66 :
    m9t06_00aaab_odBoxOk 9
      ⟨631, 663, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_67 :
    m9t06_00aaab_odBoxOk 9
      ⟨663, 695, 16, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_68 :
    m9t06_00aaab_odBoxOk 9
      ⟨695, 727, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od9_69 :
    m9t06_00aaab_odBoxOk 9
      ⟨727, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t06_00aaab_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaab_pPos m9t06_00aaab_pNeg m9t06_00aaab_pPosCol m9t06_00aaab_pNegCol
      4121 4122 11152 11154 8000 9
      48 1 10 1 m9t06_00aaab_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od9_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
