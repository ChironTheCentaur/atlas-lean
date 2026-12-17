/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1004bbaaCore

/-!
# Mixed Odd Chunk 1 for `[0.51675,0.516875]x[1.402,1.40225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t10_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_04bbaa_od1_0 :
    m9t10_04bbaa_odBoxOk 1
      ⟨16, 17, 8, 46, 10, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_1 :
    m9t10_04bbaa_odBoxOk 1
      ⟨17, 18, 8, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_2 :
    m9t10_04bbaa_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_3 :
    m9t10_04bbaa_odBoxOk 1
      ⟨19, 20, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_4 :
    m9t10_04bbaa_odBoxOk 1
      ⟨40, 41, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_5 :
    m9t10_04bbaa_odBoxOk 1
      ⟨41, 42, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_6 :
    m9t10_04bbaa_odBoxOk 1
      ⟨42, 43, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_7 :
    m9t10_04bbaa_odBoxOk 1
      ⟨43, 44, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_8 :
    m9t10_04bbaa_odBoxOk 1
      ⟨44, 45, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_9 :
    m9t10_04bbaa_odBoxOk 1
      ⟨45, 46, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_10 :
    m9t10_04bbaa_odBoxOk 1
      ⟨46, 47, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_11 :
    m9t10_04bbaa_odBoxOk 1
      ⟨47, 48, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_12 :
    m9t10_04bbaa_odBoxOk 1
      ⟨96, 97, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_13 :
    m9t10_04bbaa_odBoxOk 1
      ⟨97, 98, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_14 :
    m9t10_04bbaa_odBoxOk 1
      ⟨98, 99, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_15 :
    m9t10_04bbaa_odBoxOk 1
      ⟨99, 100, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_16 :
    m9t10_04bbaa_odBoxOk 1
      ⟨100, 101, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_17 :
    m9t10_04bbaa_odBoxOk 1
      ⟨101, 102, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_18 :
    m9t10_04bbaa_odBoxOk 1
      ⟨102, 103, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_19 :
    m9t10_04bbaa_odBoxOk 1
      ⟨103, 104, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_20 :
    m9t10_04bbaa_odBoxOk 1
      ⟨104, 105, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_21 :
    m9t10_04bbaa_odBoxOk 1
      ⟨105, 106, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_22 :
    m9t10_04bbaa_odBoxOk 1
      ⟨212, 213, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_23 :
    m9t10_04bbaa_odBoxOk 1
      ⟨213, 214, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_24 :
    m9t10_04bbaa_odBoxOk 1
      ⟨214, 215, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_25 :
    m9t10_04bbaa_odBoxOk 1
      ⟨215, 216, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_26 :
    m9t10_04bbaa_odBoxOk 1
      ⟨216, 217, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_27 :
    m9t10_04bbaa_odBoxOk 1
      ⟨217, 218, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_28 :
    m9t10_04bbaa_odBoxOk 1
      ⟨218, 219, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_29 :
    m9t10_04bbaa_odBoxOk 1
      ⟨219, 220, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_30 :
    m9t10_04bbaa_odBoxOk 1
      ⟨220, 221, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_31 :
    m9t10_04bbaa_odBoxOk 1
      ⟨221, 222, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_32 :
    m9t10_04bbaa_odBoxOk 1
      ⟨222, 223, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_33 :
    m9t10_04bbaa_odBoxOk 1
      ⟨223, 225, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_34 :
    m9t10_04bbaa_odBoxOk 1
      ⟨225, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_35 :
    m9t10_04bbaa_odBoxOk 1
      ⟨227, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_36 :
    m9t10_04bbaa_odBoxOk 1
      ⟨229, 231, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_37 :
    m9t10_04bbaa_odBoxOk 1
      ⟨231, 233, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_38 :
    m9t10_04bbaa_odBoxOk 1
      ⟨233, 235, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_39 :
    m9t10_04bbaa_odBoxOk 1
      ⟨235, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_40 :
    m9t10_04bbaa_odBoxOk 1
      ⟨239, 243, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_41 :
    m9t10_04bbaa_odBoxOk 1
      ⟨243, 247, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_42 :
    m9t10_04bbaa_odBoxOk 1
      ⟨247, 251, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_43 :
    m9t10_04bbaa_odBoxOk 1
      ⟨251, 255, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_44 :
    m9t10_04bbaa_odBoxOk 1
      ⟨255, 259, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_45 :
    m9t10_04bbaa_odBoxOk 1
      ⟨259, 263, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_46 :
    m9t10_04bbaa_odBoxOk 1
      ⟨263, 271, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_47 :
    m9t10_04bbaa_odBoxOk 1
      ⟨271, 279, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_48 :
    m9t10_04bbaa_odBoxOk 1
      ⟨279, 287, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_49 :
    m9t10_04bbaa_odBoxOk 1
      ⟨287, 295, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_50 :
    m9t10_04bbaa_odBoxOk 1
      ⟨295, 303, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_51 :
    m9t10_04bbaa_odBoxOk 1
      ⟨303, 311, 64, 44, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_52 :
    m9t10_04bbaa_odBoxOk 1
      ⟨311, 319, 64, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_53 :
    m9t10_04bbaa_odBoxOk 1
      ⟨319, 327, 64, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_54 :
    m9t10_04bbaa_odBoxOk 1
      ⟨327, 335, 64, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_55 :
    m9t10_04bbaa_odBoxOk 1
      ⟨335, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_56 :
    m9t10_04bbaa_odBoxOk 1
      ⟨351, 367, 64, 43, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_57 :
    m9t10_04bbaa_odBoxOk 1
      ⟨367, 383, 64, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_58 :
    m9t10_04bbaa_odBoxOk 1
      ⟨383, 399, 64, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_59 :
    m9t10_04bbaa_odBoxOk 1
      ⟨399, 415, 64, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_60 :
    m9t10_04bbaa_odBoxOk 1
      ⟨415, 431, 64, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_61 :
    m9t10_04bbaa_odBoxOk 1
      ⟨431, 447, 64, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_62 :
    m9t10_04bbaa_odBoxOk 1
      ⟨447, 463, 64, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_63 :
    m9t10_04bbaa_odBoxOk 1
      ⟨463, 479, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_64 :
    m9t10_04bbaa_odBoxOk 1
      ⟨479, 495, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_65 :
    m9t10_04bbaa_odBoxOk 1
      ⟨495, 511, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_66 :
    m9t10_04bbaa_odBoxOk 1
      ⟨511, 527, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_67 :
    m9t10_04bbaa_odBoxOk 1
      ⟨527, 543, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_68 :
    m9t10_04bbaa_odBoxOk 1
      ⟨543, 559, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_69 :
    m9t10_04bbaa_odBoxOk 1
      ⟨559, 575, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_70 :
    m9t10_04bbaa_odBoxOk 1
      ⟨575, 591, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_71 :
    m9t10_04bbaa_odBoxOk 1
      ⟨591, 607, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_72 :
    m9t10_04bbaa_odBoxOk 1
      ⟨607, 623, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_73 :
    m9t10_04bbaa_odBoxOk 1
      ⟨623, 655, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_74 :
    m9t10_04bbaa_odBoxOk 1
      ⟨655, 687, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_75 :
    m9t10_04bbaa_odBoxOk 1
      ⟨687, 719, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_76 :
    m9t10_04bbaa_odBoxOk 1
      ⟨719, 751, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_77 :
    m9t10_04bbaa_odBoxOk 1
      ⟨751, 783, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_78 :
    m9t10_04bbaa_odBoxOk 1
      ⟨783, 815, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_79 :
    m9t10_04bbaa_odBoxOk 1
      ⟨815, 847, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_80 :
    m9t10_04bbaa_odBoxOk 1
      ⟨847, 879, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_81 :
    m9t10_04bbaa_odBoxOk 1
      ⟨879, 911, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_82 :
    m9t10_04bbaa_odBoxOk 1
      ⟨911, 943, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_83 :
    m9t10_04bbaa_odBoxOk 1
      ⟨943, 975, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_84 :
    m9t10_04bbaa_odBoxOk 1
      ⟨975, 1007, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_85 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1007, 1071, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_86 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1071, 1135, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_87 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1135, 1199, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_88 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1199, 1263, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_89 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1263, 1327, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_90 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1327, 1391, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_91 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1391, 1455, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_92 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1455, 1519, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_93 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1519, 1583, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_94 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1583, 1711, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_95 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1711, 1839, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_96 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1839, 1967, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_97 :
    m9t10_04bbaa_odBoxOk 1
      ⟨1967, 2095, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_98 :
    m9t10_04bbaa_odBoxOk 1
      ⟨2095, 2223, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_99 :
    m9t10_04bbaa_odBoxOk 1
      ⟨2223, 2351, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_100 :
    m9t10_04bbaa_odBoxOk 1
      ⟨2351, 2479, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_101 :
    m9t10_04bbaa_odBoxOk 1
      ⟨2479, 2607, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_102 :
    m9t10_04bbaa_odBoxOk 1
      ⟨2607, 2863, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_103 :
    m9t10_04bbaa_odBoxOk 1
      ⟨2863, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 1
      48 1
      415 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 1
      48 1
      2 1 (m9t10_04bbaa_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_59 <|
  hr
private theorem m9t10_04bbaa_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 1
      48 1
      415 64 m9t10_04bbaa_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od1_103 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_04bbaa_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 1
      48 1
      2 1 m9t10_04bbaa_od1_boxes = true :=
  m9t10_04bbaa_od1_ok_s0 <|
  m9t10_04bbaa_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
