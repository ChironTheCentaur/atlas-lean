/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18bbbCore

/-!
# Mixed Odd Chunk 4 for `[0.51125,0.512]x[1.24375,1.245]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m5b_18bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18bbb_od4_0 :
    m5b_18bbb_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_1 :
    m5b_18bbb_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_2 :
    m5b_18bbb_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_3 :
    m5b_18bbb_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_4 :
    m5b_18bbb_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_5 :
    m5b_18bbb_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_6 :
    m5b_18bbb_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_7 :
    m5b_18bbb_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_8 :
    m5b_18bbb_odBoxOk 4
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_9 :
    m5b_18bbb_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_10 :
    m5b_18bbb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_11 :
    m5b_18bbb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_12 :
    m5b_18bbb_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_13 :
    m5b_18bbb_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_14 :
    m5b_18bbb_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_15 :
    m5b_18bbb_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_16 :
    m5b_18bbb_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_17 :
    m5b_18bbb_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_18 :
    m5b_18bbb_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_19 :
    m5b_18bbb_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_20 :
    m5b_18bbb_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_21 :
    m5b_18bbb_odBoxOk 4
      ⟨389, 390, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_22 :
    m5b_18bbb_odBoxOk 4
      ⟨195, 196, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_23 :
    m5b_18bbb_odBoxOk 4
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_24 :
    m5b_18bbb_odBoxOk 4
      ⟨197, 198, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_25 :
    m5b_18bbb_odBoxOk 4
      ⟨198, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_26 :
    m5b_18bbb_odBoxOk 4
      ⟨199, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_27 :
    m5b_18bbb_odBoxOk 4
      ⟨201, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_28 :
    m5b_18bbb_odBoxOk 4
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_29 :
    m5b_18bbb_odBoxOk 4
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_30 :
    m5b_18bbb_odBoxOk 4
      ⟨207, 209, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_31 :
    m5b_18bbb_odBoxOk 4
      ⟨209, 211, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_32 :
    m5b_18bbb_odBoxOk 4
      ⟨211, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_33 :
    m5b_18bbb_odBoxOk 4
      ⟨215, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_34 :
    m5b_18bbb_odBoxOk 4
      ⟨219, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_35 :
    m5b_18bbb_odBoxOk 4
      ⟨223, 227, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_36 :
    m5b_18bbb_odBoxOk 4
      ⟨227, 231, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_37 :
    m5b_18bbb_odBoxOk 4
      ⟨231, 235, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_38 :
    m5b_18bbb_odBoxOk 4
      ⟨235, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_39 :
    m5b_18bbb_odBoxOk 4
      ⟨239, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_40 :
    m5b_18bbb_odBoxOk 4
      ⟨243, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_41 :
    m5b_18bbb_odBoxOk 4
      ⟨247, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_42 :
    m5b_18bbb_odBoxOk 4
      ⟨251, 255, 32, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_43 :
    m5b_18bbb_odBoxOk 4
      ⟨255, 263, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_44 :
    m5b_18bbb_odBoxOk 4
      ⟨263, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_45 :
    m5b_18bbb_odBoxOk 4
      ⟨271, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_46 :
    m5b_18bbb_odBoxOk 4
      ⟨279, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_47 :
    m5b_18bbb_odBoxOk 4
      ⟨287, 295, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_48 :
    m5b_18bbb_odBoxOk 4
      ⟨295, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_49 :
    m5b_18bbb_odBoxOk 4
      ⟨303, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_50 :
    m5b_18bbb_odBoxOk 4
      ⟨311, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_51 :
    m5b_18bbb_odBoxOk 4
      ⟨319, 327, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_52 :
    m5b_18bbb_odBoxOk 4
      ⟨327, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_53 :
    m5b_18bbb_odBoxOk 4
      ⟨335, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_54 :
    m5b_18bbb_odBoxOk 4
      ⟨343, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_55 :
    m5b_18bbb_odBoxOk 4
      ⟨351, 359, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_56 :
    m5b_18bbb_odBoxOk 4
      ⟨359, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_57 :
    m5b_18bbb_odBoxOk 4
      ⟨367, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_58 :
    m5b_18bbb_odBoxOk 4
      ⟨375, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_59 :
    m5b_18bbb_odBoxOk 4
      ⟨383, 391, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_60 :
    m5b_18bbb_odBoxOk 4
      ⟨391, 399, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_61 :
    m5b_18bbb_odBoxOk 4
      ⟨399, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_62 :
    m5b_18bbb_odBoxOk 4
      ⟨407, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_63 :
    m5b_18bbb_odBoxOk 4
      ⟨415, 423, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_64 :
    m5b_18bbb_odBoxOk 4
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_65 :
    m5b_18bbb_odBoxOk 4
      ⟨431, 447, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_66 :
    m5b_18bbb_odBoxOk 4
      ⟨447, 463, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_67 :
    m5b_18bbb_odBoxOk 4
      ⟨463, 479, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_68 :
    m5b_18bbb_odBoxOk 4
      ⟨479, 495, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_69 :
    m5b_18bbb_odBoxOk 4
      ⟨495, 511, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_70 :
    m5b_18bbb_odBoxOk 4
      ⟨511, 527, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_71 :
    m5b_18bbb_odBoxOk 4
      ⟨527, 543, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_72 :
    m5b_18bbb_odBoxOk 4
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_73 :
    m5b_18bbb_odBoxOk 4
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_74 :
    m5b_18bbb_odBoxOk 4
      ⟨575, 591, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_75 :
    m5b_18bbb_odBoxOk 4
      ⟨591, 623, 32, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_76 :
    m5b_18bbb_odBoxOk 4
      ⟨623, 655, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_77 :
    m5b_18bbb_odBoxOk 4
      ⟨655, 687, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_78 :
    m5b_18bbb_odBoxOk 4
      ⟨687, 719, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_79 :
    m5b_18bbb_odBoxOk 4
      ⟨719, 751, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_80 :
    m5b_18bbb_odBoxOk 4
      ⟨751, 783, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_81 :
    m5b_18bbb_odBoxOk 4
      ⟨783, 815, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_82 :
    m5b_18bbb_odBoxOk 4
      ⟨815, 847, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_83 :
    m5b_18bbb_odBoxOk 4
      ⟨847, 879, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_84 :
    m5b_18bbb_odBoxOk 4
      ⟨879, 943, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_85 :
    m5b_18bbb_odBoxOk 4
      ⟨943, 1007, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_86 :
    m5b_18bbb_odBoxOk 4
      ⟨1007, 1071, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_87 :
    m5b_18bbb_odBoxOk 4
      ⟨1071, 1135, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_88 :
    m5b_18bbb_odBoxOk 4
      ⟨1135, 1199, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_89 :
    m5b_18bbb_odBoxOk 4
      ⟨1199, 1263, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_90 :
    m5b_18bbb_odBoxOk 4
      ⟨1263, 1327, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_91 :
    m5b_18bbb_odBoxOk 4
      ⟨1327, 1391, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_92 :
    m5b_18bbb_odBoxOk 4
      ⟨1391, 1455, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_93 :
    m5b_18bbb_odBoxOk 4
      ⟨1455, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bbb_pPos m5b_18bbb_pNeg m5b_18bbb_pPosCol m5b_18bbb_pNegCol
      2045 2048 4975 4980 4000 4
      48 1
      391 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bbb_pPos m5b_18bbb_pNeg m5b_18bbb_pPosCol m5b_18bbb_pNegCol
      2045 2048 4975 4980 4000 4
      48 1
      5 1 (m5b_18bbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_59 <|
  hr
private theorem m5b_18bbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bbb_pPos m5b_18bbb_pNeg m5b_18bbb_pPosCol m5b_18bbb_pNegCol
      2045 2048 4975 4980 4000 4
      48 1
      391 32 m5b_18bbb_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bbb_od4_93 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_18bbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bbb_pPos m5b_18bbb_pNeg m5b_18bbb_pPosCol m5b_18bbb_pNegCol
      2045 2048 4975 4980 4000 4
      48 1
      5 1 m5b_18bbb_od4_boxes = true :=
  m5b_18bbb_od4_ok_s0 <|
  m5b_18bbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
