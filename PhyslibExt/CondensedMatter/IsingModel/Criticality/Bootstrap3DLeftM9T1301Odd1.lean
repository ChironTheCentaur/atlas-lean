/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1301Core

/-!
# Mixed Odd Chunk 1 for `[0.515,0.516]x[1.4085,1.409]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t13_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_01_od1_0 :
    m9t13_01_odBoxOk 1
      ⟨16, 17, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_1 :
    m9t13_01_odBoxOk 1
      ⟨17, 18, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_2 :
    m9t13_01_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_3 :
    m9t13_01_odBoxOk 1
      ⟨19, 20, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_4 :
    m9t13_01_odBoxOk 1
      ⟨40, 41, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_5 :
    m9t13_01_odBoxOk 1
      ⟨41, 42, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_6 :
    m9t13_01_odBoxOk 1
      ⟨42, 43, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_7 :
    m9t13_01_odBoxOk 1
      ⟨43, 44, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_8 :
    m9t13_01_odBoxOk 1
      ⟨44, 45, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_9 :
    m9t13_01_odBoxOk 1
      ⟨90, 91, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_10 :
    m9t13_01_odBoxOk 1
      ⟨91, 92, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_11 :
    m9t13_01_odBoxOk 1
      ⟨92, 93, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_12 :
    m9t13_01_odBoxOk 1
      ⟨93, 94, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_13 :
    m9t13_01_odBoxOk 1
      ⟨94, 95, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_14 :
    m9t13_01_odBoxOk 1
      ⟨95, 96, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_15 :
    m9t13_01_odBoxOk 1
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_16 :
    m9t13_01_odBoxOk 1
      ⟨97, 98, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_17 :
    m9t13_01_odBoxOk 1
      ⟨98, 99, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_18 :
    m9t13_01_odBoxOk 1
      ⟨99, 100, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_19 :
    m9t13_01_odBoxOk 1
      ⟨100, 101, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_20 :
    m9t13_01_odBoxOk 1
      ⟨202, 203, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_21 :
    m9t13_01_odBoxOk 1
      ⟨203, 204, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_22 :
    m9t13_01_odBoxOk 1
      ⟨204, 205, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_23 :
    m9t13_01_odBoxOk 1
      ⟨205, 206, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_24 :
    m9t13_01_odBoxOk 1
      ⟨206, 207, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_25 :
    m9t13_01_odBoxOk 1
      ⟨207, 209, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_26 :
    m9t13_01_odBoxOk 1
      ⟨209, 211, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_27 :
    m9t13_01_odBoxOk 1
      ⟨211, 213, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_28 :
    m9t13_01_odBoxOk 1
      ⟨213, 215, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_29 :
    m9t13_01_odBoxOk 1
      ⟨215, 217, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_30 :
    m9t13_01_odBoxOk 1
      ⟨217, 219, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_31 :
    m9t13_01_odBoxOk 1
      ⟨219, 221, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_32 :
    m9t13_01_odBoxOk 1
      ⟨221, 223, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_33 :
    m9t13_01_odBoxOk 1
      ⟨223, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_34 :
    m9t13_01_odBoxOk 1
      ⟨225, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_35 :
    m9t13_01_odBoxOk 1
      ⟨229, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_36 :
    m9t13_01_odBoxOk 1
      ⟨233, 237, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_37 :
    m9t13_01_odBoxOk 1
      ⟨237, 241, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_38 :
    m9t13_01_odBoxOk 1
      ⟨241, 245, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_39 :
    m9t13_01_odBoxOk 1
      ⟨245, 249, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_40 :
    m9t13_01_odBoxOk 1
      ⟨249, 253, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_41 :
    m9t13_01_odBoxOk 1
      ⟨253, 257, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_42 :
    m9t13_01_odBoxOk 1
      ⟨257, 261, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_43 :
    m9t13_01_odBoxOk 1
      ⟨261, 265, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_44 :
    m9t13_01_odBoxOk 1
      ⟨265, 269, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_45 :
    m9t13_01_odBoxOk 1
      ⟨269, 273, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_46 :
    m9t13_01_odBoxOk 1
      ⟨273, 281, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_47 :
    m9t13_01_odBoxOk 1
      ⟨281, 289, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_48 :
    m9t13_01_odBoxOk 1
      ⟨289, 297, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_49 :
    m9t13_01_odBoxOk 1
      ⟨297, 305, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_50 :
    m9t13_01_odBoxOk 1
      ⟨305, 313, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_51 :
    m9t13_01_odBoxOk 1
      ⟨313, 321, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_52 :
    m9t13_01_odBoxOk 1
      ⟨321, 329, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_53 :
    m9t13_01_odBoxOk 1
      ⟨329, 337, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_54 :
    m9t13_01_odBoxOk 1
      ⟨337, 345, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_55 :
    m9t13_01_odBoxOk 1
      ⟨345, 353, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_56 :
    m9t13_01_odBoxOk 1
      ⟨353, 361, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_57 :
    m9t13_01_odBoxOk 1
      ⟨361, 369, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_58 :
    m9t13_01_odBoxOk 1
      ⟨369, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_59 :
    m9t13_01_odBoxOk 1
      ⟨385, 401, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_60 :
    m9t13_01_odBoxOk 1
      ⟨401, 417, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_61 :
    m9t13_01_odBoxOk 1
      ⟨417, 433, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_62 :
    m9t13_01_odBoxOk 1
      ⟨433, 449, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_63 :
    m9t13_01_odBoxOk 1
      ⟨449, 465, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_64 :
    m9t13_01_odBoxOk 1
      ⟨465, 481, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_65 :
    m9t13_01_odBoxOk 1
      ⟨481, 497, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_66 :
    m9t13_01_odBoxOk 1
      ⟨497, 513, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_67 :
    m9t13_01_odBoxOk 1
      ⟨513, 529, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_68 :
    m9t13_01_odBoxOk 1
      ⟨529, 545, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_69 :
    m9t13_01_odBoxOk 1
      ⟨545, 561, 64, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_70 :
    m9t13_01_odBoxOk 1
      ⟨561, 577, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_71 :
    m9t13_01_odBoxOk 1
      ⟨577, 609, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_72 :
    m9t13_01_odBoxOk 1
      ⟨609, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_73 :
    m9t13_01_odBoxOk 1
      ⟨641, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_74 :
    m9t13_01_odBoxOk 1
      ⟨673, 705, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_75 :
    m9t13_01_odBoxOk 1
      ⟨705, 737, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_76 :
    m9t13_01_odBoxOk 1
      ⟨737, 769, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_77 :
    m9t13_01_odBoxOk 1
      ⟨769, 801, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_78 :
    m9t13_01_odBoxOk 1
      ⟨801, 833, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_79 :
    m9t13_01_odBoxOk 1
      ⟨833, 865, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_80 :
    m9t13_01_odBoxOk 1
      ⟨865, 897, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_81 :
    m9t13_01_odBoxOk 1
      ⟨897, 929, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_82 :
    m9t13_01_odBoxOk 1
      ⟨929, 993, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_83 :
    m9t13_01_odBoxOk 1
      ⟨993, 1057, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_84 :
    m9t13_01_odBoxOk 1
      ⟨1057, 1121, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_85 :
    m9t13_01_odBoxOk 1
      ⟨1121, 1185, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_86 :
    m9t13_01_odBoxOk 1
      ⟨1185, 1249, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_87 :
    m9t13_01_odBoxOk 1
      ⟨1249, 1313, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_88 :
    m9t13_01_odBoxOk 1
      ⟨1313, 1377, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_89 :
    m9t13_01_odBoxOk 1
      ⟨1377, 1441, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_90 :
    m9t13_01_odBoxOk 1
      ⟨1441, 1505, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_91 :
    m9t13_01_odBoxOk 1
      ⟨1505, 1569, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_92 :
    m9t13_01_odBoxOk 1
      ⟨1569, 1697, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_93 :
    m9t13_01_odBoxOk 1
      ⟨1697, 1825, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_94 :
    m9t13_01_odBoxOk 1
      ⟨1825, 1953, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_95 :
    m9t13_01_odBoxOk 1
      ⟨1953, 2081, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_96 :
    m9t13_01_odBoxOk 1
      ⟨2081, 2209, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_97 :
    m9t13_01_odBoxOk 1
      ⟨2209, 2337, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_98 :
    m9t13_01_odBoxOk 1
      ⟨2337, 2465, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_99 :
    m9t13_01_odBoxOk 1
      ⟨2465, 2593, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_100 :
    m9t13_01_odBoxOk 1
      ⟨2593, 2721, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_101 :
    m9t13_01_odBoxOk 1
      ⟨2721, 2977, 64, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_102 :
    m9t13_01_odBoxOk 1
      ⟨2977, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_01_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_01_pPos m9t13_01_pNeg m9t13_01_pPosCol m9t13_01_pNegCol
      1030 1032 2817 2818 2000 1
      48 1
      401 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_01_pPos m9t13_01_pNeg m9t13_01_pPosCol m9t13_01_pNegCol
      1030 1032 2817 2818 2000 1
      48 1
      2 1 (m9t13_01_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_59 <|
  hr
private theorem m9t13_01_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_01_pPos m9t13_01_pNeg m9t13_01_pPosCol m9t13_01_pNegCol
      1030 1032 2817 2818 2000 1
      48 1
      401 64 m9t13_01_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_01_od1_102 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t13_01_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_01_pPos m9t13_01_pNeg m9t13_01_pPosCol m9t13_01_pNegCol
      1030 1032 2817 2818 2000 1
      48 1
      2 1 m9t13_01_od1_boxes = true :=
  m9t13_01_od1_ok_s0 <|
  m9t13_01_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
