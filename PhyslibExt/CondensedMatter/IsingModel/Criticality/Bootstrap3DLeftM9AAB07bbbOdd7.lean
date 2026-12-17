/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB07bbbCore

/-!
# Mixed Odd Chunk 7 for `[0.51675,0.517]x[1.371719,1.3725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9aab_07bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_07bbb_od7_0 :
    m9aab_07bbb_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_1 :
    m9aab_07bbb_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_2 :
    m9aab_07bbb_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_3 :
    m9aab_07bbb_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_4 :
    m9aab_07bbb_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_5 :
    m9aab_07bbb_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_6 :
    m9aab_07bbb_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_7 :
    m9aab_07bbb_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_8 :
    m9aab_07bbb_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_9 :
    m9aab_07bbb_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_10 :
    m9aab_07bbb_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_11 :
    m9aab_07bbb_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_12 :
    m9aab_07bbb_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_13 :
    m9aab_07bbb_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_14 :
    m9aab_07bbb_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_15 :
    m9aab_07bbb_odBoxOk 7
      ⟨558, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_16 :
    m9aab_07bbb_odBoxOk 7
      ⟨559, 560, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_17 :
    m9aab_07bbb_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_18 :
    m9aab_07bbb_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_19 :
    m9aab_07bbb_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_20 :
    m9aab_07bbb_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_21 :
    m9aab_07bbb_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_22 :
    m9aab_07bbb_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_23 :
    m9aab_07bbb_odBoxOk 7
      ⟨1130, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_24 :
    m9aab_07bbb_odBoxOk 7
      ⟨1131, 1132, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_25 :
    m9aab_07bbb_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_26 :
    m9aab_07bbb_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_27 :
    m9aab_07bbb_odBoxOk 7
      ⟨1134, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_28 :
    m9aab_07bbb_odBoxOk 7
      ⟨1135, 1136, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_29 :
    m9aab_07bbb_odBoxOk 7
      ⟨568, 569, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_30 :
    m9aab_07bbb_odBoxOk 7
      ⟨569, 570, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_31 :
    m9aab_07bbb_odBoxOk 7
      ⟨570, 571, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_32 :
    m9aab_07bbb_odBoxOk 7
      ⟨571, 572, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_33 :
    m9aab_07bbb_odBoxOk 7
      ⟨286, 287, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_34 :
    m9aab_07bbb_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_35 :
    m9aab_07bbb_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_36 :
    m9aab_07bbb_odBoxOk 7
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_37 :
    m9aab_07bbb_odBoxOk 7
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_38 :
    m9aab_07bbb_odBoxOk 7
      ⟨291, 292, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_39 :
    m9aab_07bbb_odBoxOk 7
      ⟨146, 147, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_40 :
    m9aab_07bbb_odBoxOk 7
      ⟨147, 148, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_41 :
    m9aab_07bbb_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_42 :
    m9aab_07bbb_odBoxOk 7
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_43 :
    m9aab_07bbb_odBoxOk 7
      ⟨150, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_44 :
    m9aab_07bbb_odBoxOk 7
      ⟨151, 152, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_45 :
    m9aab_07bbb_odBoxOk 7
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_46 :
    m9aab_07bbb_odBoxOk 7
      ⟨153, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_47 :
    m9aab_07bbb_odBoxOk 7
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_48 :
    m9aab_07bbb_odBoxOk 7
      ⟨157, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_49 :
    m9aab_07bbb_odBoxOk 7
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_50 :
    m9aab_07bbb_odBoxOk 7
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_51 :
    m9aab_07bbb_odBoxOk 7
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_52 :
    m9aab_07bbb_odBoxOk 7
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_53 :
    m9aab_07bbb_odBoxOk 7
      ⟨167, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_54 :
    m9aab_07bbb_odBoxOk 7
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_55 :
    m9aab_07bbb_odBoxOk 7
      ⟨171, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_56 :
    m9aab_07bbb_odBoxOk 7
      ⟨175, 179, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_57 :
    m9aab_07bbb_odBoxOk 7
      ⟨179, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_58 :
    m9aab_07bbb_odBoxOk 7
      ⟨183, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_59 :
    m9aab_07bbb_odBoxOk 7
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_60 :
    m9aab_07bbb_odBoxOk 7
      ⟨191, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_61 :
    m9aab_07bbb_odBoxOk 7
      ⟨195, 199, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_62 :
    m9aab_07bbb_odBoxOk 7
      ⟨199, 203, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_63 :
    m9aab_07bbb_odBoxOk 7
      ⟨203, 207, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_64 :
    m9aab_07bbb_odBoxOk 7
      ⟨207, 211, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_65 :
    m9aab_07bbb_odBoxOk 7
      ⟨211, 215, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_66 :
    m9aab_07bbb_odBoxOk 7
      ⟨215, 219, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_67 :
    m9aab_07bbb_odBoxOk 7
      ⟨219, 223, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_68 :
    m9aab_07bbb_odBoxOk 7
      ⟨223, 231, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_69 :
    m9aab_07bbb_odBoxOk 7
      ⟨231, 239, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_70 :
    m9aab_07bbb_odBoxOk 7
      ⟨239, 247, 16, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_71 :
    m9aab_07bbb_odBoxOk 7
      ⟨247, 255, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_72 :
    m9aab_07bbb_odBoxOk 7
      ⟨255, 263, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_73 :
    m9aab_07bbb_odBoxOk 7
      ⟨263, 271, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_74 :
    m9aab_07bbb_odBoxOk 7
      ⟨271, 279, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_75 :
    m9aab_07bbb_odBoxOk 7
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_76 :
    m9aab_07bbb_odBoxOk 7
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_77 :
    m9aab_07bbb_odBoxOk 7
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_78 :
    m9aab_07bbb_odBoxOk 7
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_79 :
    m9aab_07bbb_odBoxOk 7
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_80 :
    m9aab_07bbb_odBoxOk 7
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_81 :
    m9aab_07bbb_odBoxOk 7
      ⟨327, 335, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_82 :
    m9aab_07bbb_odBoxOk 7
      ⟨335, 351, 16, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_83 :
    m9aab_07bbb_odBoxOk 7
      ⟨351, 367, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_84 :
    m9aab_07bbb_odBoxOk 7
      ⟨367, 383, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_85 :
    m9aab_07bbb_odBoxOk 7
      ⟨383, 399, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_86 :
    m9aab_07bbb_odBoxOk 7
      ⟨399, 415, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_87 :
    m9aab_07bbb_odBoxOk 7
      ⟨415, 431, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_88 :
    m9aab_07bbb_odBoxOk 7
      ⟨431, 447, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_89 :
    m9aab_07bbb_odBoxOk 7
      ⟨447, 463, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_90 :
    m9aab_07bbb_odBoxOk 7
      ⟨463, 479, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_91 :
    m9aab_07bbb_odBoxOk 7
      ⟨479, 495, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_92 :
    m9aab_07bbb_odBoxOk 7
      ⟨495, 511, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_93 :
    m9aab_07bbb_odBoxOk 7
      ⟨511, 543, 16, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_94 :
    m9aab_07bbb_odBoxOk 7
      ⟨543, 575, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_95 :
    m9aab_07bbb_odBoxOk 7
      ⟨575, 607, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_96 :
    m9aab_07bbb_odBoxOk 7
      ⟨607, 639, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_97 :
    m9aab_07bbb_odBoxOk 7
      ⟨639, 671, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_98 :
    m9aab_07bbb_odBoxOk 7
      ⟨671, 703, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_99 :
    m9aab_07bbb_odBoxOk 7
      ⟨703, 735, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_100 :
    m9aab_07bbb_odBoxOk 7
      ⟨735, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 7
      48 1
      191 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 7
      48 1
      8 1 (m9aab_07bbb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_59 <|
  hr
private theorem m9aab_07bbb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 7
      48 1
      191 16 m9aab_07bbb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od7_100 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_07bbb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 7
      48 1
      8 1 m9aab_07bbb_od7_boxes = true :=
  m9aab_07bbb_od7_ok_s0 <|
  m9aab_07bbb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
