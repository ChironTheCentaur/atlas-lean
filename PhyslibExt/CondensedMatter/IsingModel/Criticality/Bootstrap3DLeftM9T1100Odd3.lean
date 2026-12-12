/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1100Core

/-!
# Mixed Odd Chunk 3 for `[0.515,0.516]x[1.404,1.4045]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t11_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_00_od3_0 :
    m9t11_00_odBoxOk 3
      ⟨256, 257, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_1 :
    m9t11_00_odBoxOk 3
      ⟨257, 259, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_2 :
    m9t11_00_odBoxOk 3
      ⟨259, 263, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_3 :
    m9t11_00_odBoxOk 3
      ⟨263, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_4 :
    m9t11_00_odBoxOk 3
      ⟨267, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_5 :
    m9t11_00_odBoxOk 3
      ⟨271, 275, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_6 :
    m9t11_00_odBoxOk 3
      ⟨275, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_7 :
    m9t11_00_odBoxOk 3
      ⟨279, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_8 :
    m9t11_00_odBoxOk 3
      ⟨283, 285, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_9 :
    m9t11_00_odBoxOk 3
      ⟨285, 287, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_10 :
    m9t11_00_odBoxOk 3
      ⟨287, 289, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_11 :
    m9t11_00_odBoxOk 3
      ⟨289, 290, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_12 :
    m9t11_00_odBoxOk 3
      ⟨290, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_13 :
    m9t11_00_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_14 :
    m9t11_00_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_15 :
    m9t11_00_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_16 :
    m9t11_00_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_17 :
    m9t11_00_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_18 :
    m9t11_00_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_19 :
    m9t11_00_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_20 :
    m9t11_00_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_21 :
    m9t11_00_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_22 :
    m9t11_00_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_23 :
    m9t11_00_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_24 :
    m9t11_00_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_25 :
    m9t11_00_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_26 :
    m9t11_00_odBoxOk 3
      ⟨152, 153, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_27 :
    m9t11_00_odBoxOk 3
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_28 :
    m9t11_00_odBoxOk 3
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_29 :
    m9t11_00_odBoxOk 3
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_30 :
    m9t11_00_odBoxOk 3
      ⟨156, 157, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_31 :
    m9t11_00_odBoxOk 3
      ⟨157, 158, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_32 :
    m9t11_00_odBoxOk 3
      ⟨79, 80, 16, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_33 :
    m9t11_00_odBoxOk 3
      ⟨80, 81, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_34 :
    m9t11_00_odBoxOk 3
      ⟨81, 82, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_35 :
    m9t11_00_odBoxOk 3
      ⟨82, 83, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_36 :
    m9t11_00_odBoxOk 3
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_37 :
    m9t11_00_odBoxOk 3
      ⟨84, 85, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_38 :
    m9t11_00_odBoxOk 3
      ⟨85, 87, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_39 :
    m9t11_00_odBoxOk 3
      ⟨87, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_40 :
    m9t11_00_odBoxOk 3
      ⟨89, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_41 :
    m9t11_00_odBoxOk 3
      ⟨91, 93, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_42 :
    m9t11_00_odBoxOk 3
      ⟨93, 95, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_43 :
    m9t11_00_odBoxOk 3
      ⟨95, 97, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_44 :
    m9t11_00_odBoxOk 3
      ⟨97, 99, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_45 :
    m9t11_00_odBoxOk 3
      ⟨99, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_46 :
    m9t11_00_odBoxOk 3
      ⟨101, 103, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_47 :
    m9t11_00_odBoxOk 3
      ⟨103, 105, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_48 :
    m9t11_00_odBoxOk 3
      ⟨105, 107, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_49 :
    m9t11_00_odBoxOk 3
      ⟨107, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_50 :
    m9t11_00_odBoxOk 3
      ⟨111, 115, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_51 :
    m9t11_00_odBoxOk 3
      ⟨115, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_52 :
    m9t11_00_odBoxOk 3
      ⟨119, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_53 :
    m9t11_00_odBoxOk 3
      ⟨123, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_54 :
    m9t11_00_odBoxOk 3
      ⟨127, 131, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_55 :
    m9t11_00_odBoxOk 3
      ⟨131, 135, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_56 :
    m9t11_00_odBoxOk 3
      ⟨135, 139, 16, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_57 :
    m9t11_00_odBoxOk 3
      ⟨139, 143, 16, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_58 :
    m9t11_00_odBoxOk 3
      ⟨143, 147, 16, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_59 :
    m9t11_00_odBoxOk 3
      ⟨147, 151, 16, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_60 :
    m9t11_00_odBoxOk 3
      ⟨151, 155, 16, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_61 :
    m9t11_00_odBoxOk 3
      ⟨155, 163, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_62 :
    m9t11_00_odBoxOk 3
      ⟨163, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_63 :
    m9t11_00_odBoxOk 3
      ⟨171, 179, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_64 :
    m9t11_00_odBoxOk 3
      ⟨179, 187, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_65 :
    m9t11_00_odBoxOk 3
      ⟨187, 195, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_66 :
    m9t11_00_odBoxOk 3
      ⟨195, 203, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_67 :
    m9t11_00_odBoxOk 3
      ⟨203, 211, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_68 :
    m9t11_00_odBoxOk 3
      ⟨211, 219, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_69 :
    m9t11_00_odBoxOk 3
      ⟨219, 227, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_70 :
    m9t11_00_odBoxOk 3
      ⟨227, 235, 16, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_71 :
    m9t11_00_odBoxOk 3
      ⟨235, 251, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_72 :
    m9t11_00_odBoxOk 3
      ⟨251, 267, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_73 :
    m9t11_00_odBoxOk 3
      ⟨267, 283, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_74 :
    m9t11_00_odBoxOk 3
      ⟨283, 299, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_75 :
    m9t11_00_odBoxOk 3
      ⟨299, 315, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_76 :
    m9t11_00_odBoxOk 3
      ⟨315, 331, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_77 :
    m9t11_00_odBoxOk 3
      ⟨331, 347, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_78 :
    m9t11_00_odBoxOk 3
      ⟨347, 363, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_79 :
    m9t11_00_odBoxOk 3
      ⟨363, 395, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_80 :
    m9t11_00_odBoxOk 3
      ⟨395, 427, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_81 :
    m9t11_00_odBoxOk 3
      ⟨427, 459, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_82 :
    m9t11_00_odBoxOk 3
      ⟨459, 491, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_83 :
    m9t11_00_odBoxOk 3
      ⟨491, 523, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_84 :
    m9t11_00_odBoxOk 3
      ⟨523, 555, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_85 :
    m9t11_00_odBoxOk 3
      ⟨555, 587, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_86 :
    m9t11_00_odBoxOk 3
      ⟨587, 619, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_87 :
    m9t11_00_odBoxOk 3
      ⟨619, 683, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_88 :
    m9t11_00_odBoxOk 3
      ⟨683, 747, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_89 :
    m9t11_00_odBoxOk 3
      ⟨747, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_00_pPos m9t11_00_pNeg m9t11_00_pPosCol m9t11_00_pNegCol
      1030 1032 2808 2809 2000 3
      48 1
      151 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_00_pPos m9t11_00_pNeg m9t11_00_pPosCol m9t11_00_pNegCol
      1030 1032 2808 2809 2000 3
      48 1
      4 1 (m9t11_00_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_59 <|
  hr
private theorem m9t11_00_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_00_pPos m9t11_00_pNeg m9t11_00_pPosCol m9t11_00_pNegCol
      1030 1032 2808 2809 2000 3
      48 1
      151 16 m9t11_00_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od3_89 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t11_00_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_00_pPos m9t11_00_pNeg m9t11_00_pPosCol m9t11_00_pNegCol
      1030 1032 2808 2809 2000 3
      48 1
      4 1 m9t11_00_od3_boxes = true :=
  m9t11_00_od3_ok_s0 <|
  m9t11_00_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
