/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B11aCore

/-!
# Mixed Odd Chunk 3 for `[0.509,0.5105]x[1.295,1.2975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5b_11a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_11a_od3_0 :
    m5b_11a_odBoxOk 3
      ⟨64, 65, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_1 :
    m5b_11a_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_2 :
    m5b_11a_odBoxOk 3
      ⟨66, 67, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_3 :
    m5b_11a_odBoxOk 3
      ⟨67, 68, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_4 :
    m5b_11a_odBoxOk 3
      ⟨136, 137, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_5 :
    m5b_11a_odBoxOk 3
      ⟨137, 138, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_6 :
    m5b_11a_odBoxOk 3
      ⟨138, 139, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_7 :
    m5b_11a_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_8 :
    m5b_11a_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_9 :
    m5b_11a_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_10 :
    m5b_11a_odBoxOk 3
      ⟨142, 143, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_11 :
    m5b_11a_odBoxOk 3
      ⟨143, 144, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_12 :
    m5b_11a_odBoxOk 3
      ⟨288, 289, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_13 :
    m5b_11a_odBoxOk 3
      ⟨289, 290, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_14 :
    m5b_11a_odBoxOk 3
      ⟨290, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_15 :
    m5b_11a_odBoxOk 3
      ⟨291, 292, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_16 :
    m5b_11a_odBoxOk 3
      ⟨146, 147, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_17 :
    m5b_11a_odBoxOk 3
      ⟨147, 148, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_18 :
    m5b_11a_odBoxOk 3
      ⟨148, 149, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_19 :
    m5b_11a_odBoxOk 3
      ⟨149, 150, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_20 :
    m5b_11a_odBoxOk 3
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_21 :
    m5b_11a_odBoxOk 3
      ⟨151, 152, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_22 :
    m5b_11a_odBoxOk 3
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_23 :
    m5b_11a_odBoxOk 3
      ⟨153, 154, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_24 :
    m5b_11a_odBoxOk 3
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_25 :
    m5b_11a_odBoxOk 3
      ⟨155, 156, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_26 :
    m5b_11a_odBoxOk 3
      ⟨156, 157, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_27 :
    m5b_11a_odBoxOk 3
      ⟨157, 158, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_28 :
    m5b_11a_odBoxOk 3
      ⟨79, 80, 16, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_29 :
    m5b_11a_odBoxOk 3
      ⟨80, 81, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_30 :
    m5b_11a_odBoxOk 3
      ⟨81, 82, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_31 :
    m5b_11a_odBoxOk 3
      ⟨82, 83, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_32 :
    m5b_11a_odBoxOk 3
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_33 :
    m5b_11a_odBoxOk 3
      ⟨84, 85, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_34 :
    m5b_11a_odBoxOk 3
      ⟨85, 86, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_35 :
    m5b_11a_odBoxOk 3
      ⟨86, 87, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_36 :
    m5b_11a_odBoxOk 3
      ⟨87, 88, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_37 :
    m5b_11a_odBoxOk 3
      ⟨88, 89, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_38 :
    m5b_11a_odBoxOk 3
      ⟨89, 90, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_39 :
    m5b_11a_odBoxOk 3
      ⟨45, 46, 8, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_40 :
    m5b_11a_odBoxOk 3
      ⟨46, 47, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_41 :
    m5b_11a_odBoxOk 3
      ⟨47, 48, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_42 :
    m5b_11a_odBoxOk 3
      ⟨48, 49, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_43 :
    m5b_11a_odBoxOk 3
      ⟨49, 50, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_44 :
    m5b_11a_odBoxOk 3
      ⟨50, 51, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_45 :
    m5b_11a_odBoxOk 3
      ⟨51, 52, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_46 :
    m5b_11a_odBoxOk 3
      ⟨52, 53, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_47 :
    m5b_11a_odBoxOk 3
      ⟨53, 54, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_48 :
    m5b_11a_odBoxOk 3
      ⟨54, 55, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_49 :
    m5b_11a_odBoxOk 3
      ⟨55, 56, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_50 :
    m5b_11a_odBoxOk 3
      ⟨56, 57, 8, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_51 :
    m5b_11a_odBoxOk 3
      ⟨57, 59, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_52 :
    m5b_11a_odBoxOk 3
      ⟨59, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_53 :
    m5b_11a_odBoxOk 3
      ⟨61, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_54 :
    m5b_11a_odBoxOk 3
      ⟨63, 65, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_55 :
    m5b_11a_odBoxOk 3
      ⟨65, 67, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_56 :
    m5b_11a_odBoxOk 3
      ⟨67, 69, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_57 :
    m5b_11a_odBoxOk 3
      ⟨69, 71, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_58 :
    m5b_11a_odBoxOk 3
      ⟨71, 73, 8, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_59 :
    m5b_11a_odBoxOk 3
      ⟨73, 75, 8, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_60 :
    m5b_11a_odBoxOk 3
      ⟨75, 77, 8, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_61 :
    m5b_11a_odBoxOk 3
      ⟨77, 79, 8, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_62 :
    m5b_11a_odBoxOk 3
      ⟨79, 81, 8, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_63 :
    m5b_11a_odBoxOk 3
      ⟨81, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_64 :
    m5b_11a_odBoxOk 3
      ⟨85, 89, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_65 :
    m5b_11a_odBoxOk 3
      ⟨89, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_66 :
    m5b_11a_odBoxOk 3
      ⟨93, 97, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_67 :
    m5b_11a_odBoxOk 3
      ⟨97, 101, 8, 36, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_68 :
    m5b_11a_odBoxOk 3
      ⟨101, 105, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_69 :
    m5b_11a_odBoxOk 3
      ⟨105, 109, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_70 :
    m5b_11a_odBoxOk 3
      ⟨109, 113, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_71 :
    m5b_11a_odBoxOk 3
      ⟨113, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_72 :
    m5b_11a_odBoxOk 3
      ⟨117, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_73 :
    m5b_11a_odBoxOk 3
      ⟨121, 125, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_74 :
    m5b_11a_odBoxOk 3
      ⟨125, 129, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_75 :
    m5b_11a_odBoxOk 3
      ⟨129, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_76 :
    m5b_11a_odBoxOk 3
      ⟨137, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_77 :
    m5b_11a_odBoxOk 3
      ⟨145, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_78 :
    m5b_11a_odBoxOk 3
      ⟨153, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_79 :
    m5b_11a_odBoxOk 3
      ⟨161, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_80 :
    m5b_11a_odBoxOk 3
      ⟨169, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_81 :
    m5b_11a_odBoxOk 3
      ⟨177, 185, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_82 :
    m5b_11a_odBoxOk 3
      ⟨185, 193, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_83 :
    m5b_11a_odBoxOk 3
      ⟨193, 201, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_84 :
    m5b_11a_odBoxOk 3
      ⟨201, 209, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_85 :
    m5b_11a_odBoxOk 3
      ⟨209, 217, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_86 :
    m5b_11a_odBoxOk 3
      ⟨217, 225, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_87 :
    m5b_11a_odBoxOk 3
      ⟨225, 241, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_88 :
    m5b_11a_odBoxOk 3
      ⟨241, 257, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_89 :
    m5b_11a_odBoxOk 3
      ⟨257, 273, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_90 :
    m5b_11a_odBoxOk 3
      ⟨273, 289, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_91 :
    m5b_11a_odBoxOk 3
      ⟨289, 305, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_92 :
    m5b_11a_odBoxOk 3
      ⟨305, 321, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_93 :
    m5b_11a_odBoxOk 3
      ⟨321, 337, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_94 :
    m5b_11a_odBoxOk 3
      ⟨337, 353, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_95 :
    m5b_11a_odBoxOk 3
      ⟨706, 737, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_96 :
    m5b_11a_odBoxOk 3
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_11a_pPos m5b_11a_pNeg m5b_11a_pPosCol m5b_11a_pNegCol
      1018 1021 2590 2595 2000 3
      48 1
      75 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_11a_pPos m5b_11a_pNeg m5b_11a_pPosCol m5b_11a_pNegCol
      1018 1021 2590 2595 2000 3
      48 1
      4 1 (m5b_11a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_59 <|
  hr
private theorem m5b_11a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_11a_pPos m5b_11a_pNeg m5b_11a_pPosCol m5b_11a_pNegCol
      1018 1021 2590 2595 2000 3
      48 1
      75 8 m5b_11a_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od3_96 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_11a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_11a_pPos m5b_11a_pNeg m5b_11a_pPosCol m5b_11a_pNegCol
      1018 1021 2590 2595 2000 3
      48 1
      4 1 m5b_11a_od3_boxes = true :=
  m5b_11a_od3_ok_s0 <|
  m5b_11a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
