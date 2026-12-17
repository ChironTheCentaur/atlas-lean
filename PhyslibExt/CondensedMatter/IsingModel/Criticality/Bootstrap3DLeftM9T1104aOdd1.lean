/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1104aCore

/-!
# Mixed Odd Chunk 1 for `[0.516,0.5165]x[1.404,1.4045]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t11_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_04a_od1_0 :
    m9t11_04a_odBoxOk 1
      ⟨16, 17, 8, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_1 :
    m9t11_04a_odBoxOk 1
      ⟨17, 18, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_2 :
    m9t11_04a_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_3 :
    m9t11_04a_odBoxOk 1
      ⟨19, 20, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_4 :
    m9t11_04a_odBoxOk 1
      ⟨40, 41, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_5 :
    m9t11_04a_odBoxOk 1
      ⟨41, 42, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_6 :
    m9t11_04a_odBoxOk 1
      ⟨42, 43, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_7 :
    m9t11_04a_odBoxOk 1
      ⟨43, 44, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_8 :
    m9t11_04a_odBoxOk 1
      ⟨44, 45, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_9 :
    m9t11_04a_odBoxOk 1
      ⟨45, 46, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_10 :
    m9t11_04a_odBoxOk 1
      ⟨46, 47, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_11 :
    m9t11_04a_odBoxOk 1
      ⟨94, 95, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_12 :
    m9t11_04a_odBoxOk 1
      ⟨95, 96, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_13 :
    m9t11_04a_odBoxOk 1
      ⟨96, 97, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_14 :
    m9t11_04a_odBoxOk 1
      ⟨97, 98, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_15 :
    m9t11_04a_odBoxOk 1
      ⟨98, 99, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_16 :
    m9t11_04a_odBoxOk 1
      ⟨99, 100, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_17 :
    m9t11_04a_odBoxOk 1
      ⟨100, 101, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_18 :
    m9t11_04a_odBoxOk 1
      ⟨101, 102, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_19 :
    m9t11_04a_odBoxOk 1
      ⟨102, 103, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_20 :
    m9t11_04a_odBoxOk 1
      ⟨206, 207, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_21 :
    m9t11_04a_odBoxOk 1
      ⟨207, 208, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_22 :
    m9t11_04a_odBoxOk 1
      ⟨208, 209, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_23 :
    m9t11_04a_odBoxOk 1
      ⟨209, 210, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_24 :
    m9t11_04a_odBoxOk 1
      ⟨210, 211, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_25 :
    m9t11_04a_odBoxOk 1
      ⟨211, 212, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_26 :
    m9t11_04a_odBoxOk 1
      ⟨212, 213, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_27 :
    m9t11_04a_odBoxOk 1
      ⟨213, 214, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_28 :
    m9t11_04a_odBoxOk 1
      ⟨214, 215, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_29 :
    m9t11_04a_odBoxOk 1
      ⟨215, 217, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_30 :
    m9t11_04a_odBoxOk 1
      ⟨217, 219, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_31 :
    m9t11_04a_odBoxOk 1
      ⟨219, 221, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_32 :
    m9t11_04a_odBoxOk 1
      ⟨221, 223, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_33 :
    m9t11_04a_odBoxOk 1
      ⟨223, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_34 :
    m9t11_04a_odBoxOk 1
      ⟨225, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_35 :
    m9t11_04a_odBoxOk 1
      ⟨227, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_36 :
    m9t11_04a_odBoxOk 1
      ⟨231, 235, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_37 :
    m9t11_04a_odBoxOk 1
      ⟨235, 239, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_38 :
    m9t11_04a_odBoxOk 1
      ⟨239, 243, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_39 :
    m9t11_04a_odBoxOk 1
      ⟨243, 247, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_40 :
    m9t11_04a_odBoxOk 1
      ⟨247, 251, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_41 :
    m9t11_04a_odBoxOk 1
      ⟨251, 255, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_42 :
    m9t11_04a_odBoxOk 1
      ⟨255, 263, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_43 :
    m9t11_04a_odBoxOk 1
      ⟨263, 271, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_44 :
    m9t11_04a_odBoxOk 1
      ⟨271, 279, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_45 :
    m9t11_04a_odBoxOk 1
      ⟨279, 287, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_46 :
    m9t11_04a_odBoxOk 1
      ⟨287, 295, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_47 :
    m9t11_04a_odBoxOk 1
      ⟨295, 303, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_48 :
    m9t11_04a_odBoxOk 1
      ⟨303, 311, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_49 :
    m9t11_04a_odBoxOk 1
      ⟨311, 319, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_50 :
    m9t11_04a_odBoxOk 1
      ⟨319, 327, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_51 :
    m9t11_04a_odBoxOk 1
      ⟨327, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_52 :
    m9t11_04a_odBoxOk 1
      ⟨343, 359, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_53 :
    m9t11_04a_odBoxOk 1
      ⟨359, 375, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_54 :
    m9t11_04a_odBoxOk 1
      ⟨375, 391, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_55 :
    m9t11_04a_odBoxOk 1
      ⟨391, 407, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_56 :
    m9t11_04a_odBoxOk 1
      ⟨407, 423, 64, 42, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_57 :
    m9t11_04a_odBoxOk 1
      ⟨423, 439, 64, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_58 :
    m9t11_04a_odBoxOk 1
      ⟨439, 455, 64, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_59 :
    m9t11_04a_odBoxOk 1
      ⟨455, 471, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_60 :
    m9t11_04a_odBoxOk 1
      ⟨471, 487, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_61 :
    m9t11_04a_odBoxOk 1
      ⟨487, 503, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_62 :
    m9t11_04a_odBoxOk 1
      ⟨503, 519, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_63 :
    m9t11_04a_odBoxOk 1
      ⟨519, 535, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_64 :
    m9t11_04a_odBoxOk 1
      ⟨535, 551, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_65 :
    m9t11_04a_odBoxOk 1
      ⟨551, 583, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_66 :
    m9t11_04a_odBoxOk 1
      ⟨583, 615, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_67 :
    m9t11_04a_odBoxOk 1
      ⟨615, 647, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_68 :
    m9t11_04a_odBoxOk 1
      ⟨647, 679, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_69 :
    m9t11_04a_odBoxOk 1
      ⟨679, 711, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_70 :
    m9t11_04a_odBoxOk 1
      ⟨711, 743, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_71 :
    m9t11_04a_odBoxOk 1
      ⟨743, 775, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_72 :
    m9t11_04a_odBoxOk 1
      ⟨775, 807, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_73 :
    m9t11_04a_odBoxOk 1
      ⟨807, 839, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_74 :
    m9t11_04a_odBoxOk 1
      ⟨839, 871, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_75 :
    m9t11_04a_odBoxOk 1
      ⟨871, 903, 64, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_76 :
    m9t11_04a_odBoxOk 1
      ⟨903, 967, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_77 :
    m9t11_04a_odBoxOk 1
      ⟨967, 1031, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_78 :
    m9t11_04a_odBoxOk 1
      ⟨1031, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_79 :
    m9t11_04a_odBoxOk 1
      ⟨1095, 1159, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_80 :
    m9t11_04a_odBoxOk 1
      ⟨1159, 1223, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_81 :
    m9t11_04a_odBoxOk 1
      ⟨1223, 1287, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_82 :
    m9t11_04a_odBoxOk 1
      ⟨1287, 1351, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_83 :
    m9t11_04a_odBoxOk 1
      ⟨1351, 1415, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_84 :
    m9t11_04a_odBoxOk 1
      ⟨1415, 1543, 64, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_85 :
    m9t11_04a_odBoxOk 1
      ⟨1543, 1671, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_86 :
    m9t11_04a_odBoxOk 1
      ⟨1671, 1799, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_87 :
    m9t11_04a_odBoxOk 1
      ⟨1799, 1927, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_88 :
    m9t11_04a_odBoxOk 1
      ⟨1927, 2055, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_89 :
    m9t11_04a_odBoxOk 1
      ⟨2055, 2183, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_90 :
    m9t11_04a_odBoxOk 1
      ⟨2183, 2311, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_91 :
    m9t11_04a_odBoxOk 1
      ⟨2311, 2439, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_92 :
    m9t11_04a_odBoxOk 1
      ⟨2439, 2695, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_93 :
    m9t11_04a_odBoxOk 1
      ⟨2695, 2951, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_94 :
    m9t11_04a_odBoxOk 1
      ⟨2951, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04a_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04a_pPos m9t11_04a_pNeg m9t11_04a_pPosCol m9t11_04a_pNegCol
      1032 1033 2808 2809 2000 1
      48 1
      471 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04a_pPos m9t11_04a_pNeg m9t11_04a_pPosCol m9t11_04a_pNegCol
      1032 1033 2808 2809 2000 1
      48 1
      2 1 (m9t11_04a_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_59 <|
  hr
private theorem m9t11_04a_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04a_pPos m9t11_04a_pNeg m9t11_04a_pPosCol m9t11_04a_pNegCol
      1032 1033 2808 2809 2000 1
      48 1
      471 64 m9t11_04a_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04a_od1_94 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t11_04a_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04a_pPos m9t11_04a_pNeg m9t11_04a_pPosCol m9t11_04a_pNegCol
      1032 1033 2808 2809 2000 1
      48 1
      2 1 m9t11_04a_od1_boxes = true :=
  m9t11_04a_od1_ok_s0 <|
  m9t11_04a_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
