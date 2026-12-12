/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1104aCore

/-!
# Mixed Odd Chunk 3 for `[0.516,0.5165]x[1.404,1.4045]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t11_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_04a_od3_0 :
    m9t11_04a_odBoxOk 3
      ⟨256, 257, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_1 :
    m9t11_04a_odBoxOk 3
      ⟨257, 259, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_2 :
    m9t11_04a_odBoxOk 3
      ⟨259, 263, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_3 :
    m9t11_04a_odBoxOk 3
      ⟨263, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_4 :
    m9t11_04a_odBoxOk 3
      ⟨267, 271, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_5 :
    m9t11_04a_odBoxOk 3
      ⟨271, 275, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_6 :
    m9t11_04a_odBoxOk 3
      ⟨275, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_7 :
    m9t11_04a_odBoxOk 3
      ⟨279, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_8 :
    m9t11_04a_odBoxOk 3
      ⟨283, 285, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_9 :
    m9t11_04a_odBoxOk 3
      ⟨285, 287, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_10 :
    m9t11_04a_odBoxOk 3
      ⟨287, 289, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_11 :
    m9t11_04a_odBoxOk 3
      ⟨289, 290, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_12 :
    m9t11_04a_odBoxOk 3
      ⟨290, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_13 :
    m9t11_04a_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_14 :
    m9t11_04a_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_15 :
    m9t11_04a_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_16 :
    m9t11_04a_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_17 :
    m9t11_04a_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_18 :
    m9t11_04a_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_19 :
    m9t11_04a_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_20 :
    m9t11_04a_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_21 :
    m9t11_04a_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_22 :
    m9t11_04a_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_23 :
    m9t11_04a_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_24 :
    m9t11_04a_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_25 :
    m9t11_04a_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_26 :
    m9t11_04a_odBoxOk 3
      ⟨152, 153, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_27 :
    m9t11_04a_odBoxOk 3
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_28 :
    m9t11_04a_odBoxOk 3
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_29 :
    m9t11_04a_odBoxOk 3
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_30 :
    m9t11_04a_odBoxOk 3
      ⟨156, 157, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_31 :
    m9t11_04a_odBoxOk 3
      ⟨157, 158, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_32 :
    m9t11_04a_odBoxOk 3
      ⟨79, 80, 16, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_33 :
    m9t11_04a_odBoxOk 3
      ⟨80, 81, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_34 :
    m9t11_04a_odBoxOk 3
      ⟨81, 82, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_35 :
    m9t11_04a_odBoxOk 3
      ⟨82, 83, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_36 :
    m9t11_04a_odBoxOk 3
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_37 :
    m9t11_04a_odBoxOk 3
      ⟨84, 85, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_38 :
    m9t11_04a_odBoxOk 3
      ⟨85, 86, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_39 :
    m9t11_04a_odBoxOk 3
      ⟨43, 44, 8, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_40 :
    m9t11_04a_odBoxOk 3
      ⟨44, 45, 8, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_41 :
    m9t11_04a_odBoxOk 3
      ⟨45, 46, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_42 :
    m9t11_04a_odBoxOk 3
      ⟨46, 47, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_43 :
    m9t11_04a_odBoxOk 3
      ⟨47, 48, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_44 :
    m9t11_04a_odBoxOk 3
      ⟨48, 49, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_45 :
    m9t11_04a_odBoxOk 3
      ⟨49, 50, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_46 :
    m9t11_04a_odBoxOk 3
      ⟨50, 51, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_47 :
    m9t11_04a_odBoxOk 3
      ⟨51, 52, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_48 :
    m9t11_04a_odBoxOk 3
      ⟨52, 53, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_49 :
    m9t11_04a_odBoxOk 3
      ⟨53, 55, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_50 :
    m9t11_04a_odBoxOk 3
      ⟨55, 57, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_51 :
    m9t11_04a_odBoxOk 3
      ⟨57, 59, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_52 :
    m9t11_04a_odBoxOk 3
      ⟨59, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_53 :
    m9t11_04a_odBoxOk 3
      ⟨61, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_54 :
    m9t11_04a_odBoxOk 3
      ⟨63, 65, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_55 :
    m9t11_04a_odBoxOk 3
      ⟨65, 67, 8, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_56 :
    m9t11_04a_odBoxOk 3
      ⟨67, 69, 8, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_57 :
    m9t11_04a_odBoxOk 3
      ⟨69, 71, 8, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_58 :
    m9t11_04a_odBoxOk 3
      ⟨71, 73, 8, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_59 :
    m9t11_04a_odBoxOk 3
      ⟨73, 75, 8, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_60 :
    m9t11_04a_odBoxOk 3
      ⟨75, 77, 8, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_61 :
    m9t11_04a_odBoxOk 3
      ⟨77, 79, 8, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_62 :
    m9t11_04a_odBoxOk 3
      ⟨79, 83, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_63 :
    m9t11_04a_odBoxOk 3
      ⟨83, 87, 8, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_64 :
    m9t11_04a_odBoxOk 3
      ⟨87, 91, 8, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_65 :
    m9t11_04a_odBoxOk 3
      ⟨91, 95, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_66 :
    m9t11_04a_odBoxOk 3
      ⟨95, 99, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_67 :
    m9t11_04a_odBoxOk 3
      ⟨99, 103, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_68 :
    m9t11_04a_odBoxOk 3
      ⟨103, 107, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_69 :
    m9t11_04a_odBoxOk 3
      ⟨107, 111, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_70 :
    m9t11_04a_odBoxOk 3
      ⟨111, 115, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_71 :
    m9t11_04a_odBoxOk 3
      ⟨115, 119, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_72 :
    m9t11_04a_odBoxOk 3
      ⟨119, 127, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_73 :
    m9t11_04a_odBoxOk 3
      ⟨127, 135, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_74 :
    m9t11_04a_odBoxOk 3
      ⟨135, 143, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_75 :
    m9t11_04a_odBoxOk 3
      ⟨143, 151, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_76 :
    m9t11_04a_odBoxOk 3
      ⟨151, 159, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_77 :
    m9t11_04a_odBoxOk 3
      ⟨159, 167, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_78 :
    m9t11_04a_odBoxOk 3
      ⟨167, 175, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_79 :
    m9t11_04a_odBoxOk 3
      ⟨175, 183, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_80 :
    m9t11_04a_odBoxOk 3
      ⟨183, 199, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_81 :
    m9t11_04a_odBoxOk 3
      ⟨199, 215, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_82 :
    m9t11_04a_odBoxOk 3
      ⟨215, 231, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_83 :
    m9t11_04a_odBoxOk 3
      ⟨231, 247, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_84 :
    m9t11_04a_odBoxOk 3
      ⟨247, 263, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_85 :
    m9t11_04a_odBoxOk 3
      ⟨263, 279, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_86 :
    m9t11_04a_odBoxOk 3
      ⟨279, 295, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_87 :
    m9t11_04a_odBoxOk 3
      ⟨295, 327, 8, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_88 :
    m9t11_04a_odBoxOk 3
      ⟨327, 359, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_89 :
    m9t11_04a_odBoxOk 3
      ⟨359, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04a_pPos m9t11_04a_pNeg m9t11_04a_pPosCol m9t11_04a_pNegCol
      1032 1033 2808 2809 2000 3
      48 1
      75 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04a_pPos m9t11_04a_pNeg m9t11_04a_pPosCol m9t11_04a_pNegCol
      1032 1033 2808 2809 2000 3
      48 1
      4 1 (m9t11_04a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_59 <|
  hr
private theorem m9t11_04a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04a_pPos m9t11_04a_pNeg m9t11_04a_pPosCol m9t11_04a_pNegCol
      1032 1033 2808 2809 2000 3
      48 1
      75 8 m9t11_04a_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od3_89 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t11_04a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04a_pPos m9t11_04a_pNeg m9t11_04a_pPosCol m9t11_04a_pNegCol
      1032 1033 2808 2809 2000 3
      48 1
      4 1 m9t11_04a_od3_boxes = true :=
  m9t11_04a_od3_ok_s0 <|
  m9t11_04a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
