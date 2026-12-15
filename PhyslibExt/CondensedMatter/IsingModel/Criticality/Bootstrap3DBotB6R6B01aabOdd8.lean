/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R6B01aabCore

/-!
# Mixed Odd Chunk 8 for `[0.517744,0.517787]x[1.3998,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6r6b_01aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r6b_01aab_od8_0 :
    b6r6b_01aab_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_1 :
    b6r6b_01aab_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_2 :
    b6r6b_01aab_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_3 :
    b6r6b_01aab_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_4 :
    b6r6b_01aab_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_5 :
    b6r6b_01aab_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_6 :
    b6r6b_01aab_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_7 :
    b6r6b_01aab_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_8 :
    b6r6b_01aab_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_9 :
    b6r6b_01aab_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_10 :
    b6r6b_01aab_odBoxOk 8
      ⟨158, 159, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_11 :
    b6r6b_01aab_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_12 :
    b6r6b_01aab_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_13 :
    b6r6b_01aab_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_14 :
    b6r6b_01aab_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_15 :
    b6r6b_01aab_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_16 :
    b6r6b_01aab_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_17 :
    b6r6b_01aab_odBoxOk 8
      ⟨324, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_18 :
    b6r6b_01aab_odBoxOk 8
      ⟨325, 326, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_19 :
    b6r6b_01aab_odBoxOk 8
      ⟨326, 327, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_20 :
    b6r6b_01aab_odBoxOk 8
      ⟨327, 328, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_21 :
    b6r6b_01aab_odBoxOk 8
      ⟨328, 329, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_22 :
    b6r6b_01aab_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_23 :
    b6r6b_01aab_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_24 :
    b6r6b_01aab_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_25 :
    b6r6b_01aab_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_26 :
    b6r6b_01aab_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_27 :
    b6r6b_01aab_odBoxOk 8
      ⟨167, 168, 16, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_28 :
    b6r6b_01aab_odBoxOk 8
      ⟨168, 169, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_29 :
    b6r6b_01aab_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_30 :
    b6r6b_01aab_odBoxOk 8
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_31 :
    b6r6b_01aab_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_32 :
    b6r6b_01aab_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_33 :
    b6r6b_01aab_odBoxOk 8
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_34 :
    b6r6b_01aab_odBoxOk 8
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_35 :
    b6r6b_01aab_odBoxOk 8
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_36 :
    b6r6b_01aab_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_37 :
    b6r6b_01aab_odBoxOk 8
      ⟨177, 179, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_38 :
    b6r6b_01aab_odBoxOk 8
      ⟨179, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_39 :
    b6r6b_01aab_odBoxOk 8
      ⟨181, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_40 :
    b6r6b_01aab_odBoxOk 8
      ⟨183, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_41 :
    b6r6b_01aab_odBoxOk 8
      ⟨185, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_42 :
    b6r6b_01aab_odBoxOk 8
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_43 :
    b6r6b_01aab_odBoxOk 8
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_44 :
    b6r6b_01aab_odBoxOk 8
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_45 :
    b6r6b_01aab_odBoxOk 8
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_46 :
    b6r6b_01aab_odBoxOk 8
      ⟨195, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_47 :
    b6r6b_01aab_odBoxOk 8
      ⟨197, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_48 :
    b6r6b_01aab_odBoxOk 8
      ⟨199, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_49 :
    b6r6b_01aab_odBoxOk 8
      ⟨201, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_50 :
    b6r6b_01aab_odBoxOk 8
      ⟨203, 205, 16, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_51 :
    b6r6b_01aab_odBoxOk 8
      ⟨205, 207, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_52 :
    b6r6b_01aab_odBoxOk 8
      ⟨207, 211, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_53 :
    b6r6b_01aab_odBoxOk 8
      ⟨211, 215, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_54 :
    b6r6b_01aab_odBoxOk 8
      ⟨215, 219, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_55 :
    b6r6b_01aab_odBoxOk 8
      ⟨219, 223, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_56 :
    b6r6b_01aab_odBoxOk 8
      ⟨223, 227, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_57 :
    b6r6b_01aab_odBoxOk 8
      ⟨227, 231, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_58 :
    b6r6b_01aab_odBoxOk 8
      ⟨231, 235, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_59 :
    b6r6b_01aab_odBoxOk 8
      ⟨235, 239, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_60 :
    b6r6b_01aab_odBoxOk 8
      ⟨239, 243, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_61 :
    b6r6b_01aab_odBoxOk 8
      ⟨243, 247, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_62 :
    b6r6b_01aab_odBoxOk 8
      ⟨247, 251, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_63 :
    b6r6b_01aab_odBoxOk 8
      ⟨251, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_64 :
    b6r6b_01aab_odBoxOk 8
      ⟨255, 263, 16, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_65 :
    b6r6b_01aab_odBoxOk 8
      ⟨263, 271, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_66 :
    b6r6b_01aab_odBoxOk 8
      ⟨271, 279, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_67 :
    b6r6b_01aab_odBoxOk 8
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_68 :
    b6r6b_01aab_odBoxOk 8
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_69 :
    b6r6b_01aab_odBoxOk 8
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_70 :
    b6r6b_01aab_odBoxOk 8
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_71 :
    b6r6b_01aab_odBoxOk 8
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_72 :
    b6r6b_01aab_odBoxOk 8
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_73 :
    b6r6b_01aab_odBoxOk 8
      ⟨327, 335, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_74 :
    b6r6b_01aab_odBoxOk 8
      ⟨335, 343, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_75 :
    b6r6b_01aab_odBoxOk 8
      ⟨343, 359, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_76 :
    b6r6b_01aab_odBoxOk 8
      ⟨359, 375, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_77 :
    b6r6b_01aab_odBoxOk 8
      ⟨375, 391, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_78 :
    b6r6b_01aab_odBoxOk 8
      ⟨391, 407, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_79 :
    b6r6b_01aab_odBoxOk 8
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_80 :
    b6r6b_01aab_odBoxOk 8
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_81 :
    b6r6b_01aab_odBoxOk 8
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_82 :
    b6r6b_01aab_odBoxOk 8
      ⟨455, 471, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_83 :
    b6r6b_01aab_odBoxOk 8
      ⟨471, 487, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_84 :
    b6r6b_01aab_odBoxOk 8
      ⟨487, 503, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_85 :
    b6r6b_01aab_odBoxOk 8
      ⟨503, 519, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_86 :
    b6r6b_01aab_odBoxOk 8
      ⟨519, 535, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_87 :
    b6r6b_01aab_odBoxOk 8
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_88 :
    b6r6b_01aab_odBoxOk 8
      ⟨551, 583, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_89 :
    b6r6b_01aab_odBoxOk 8
      ⟨583, 615, 16, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_90 :
    b6r6b_01aab_odBoxOk 8
      ⟨615, 647, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_91 :
    b6r6b_01aab_odBoxOk 8
      ⟨647, 679, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_92 :
    b6r6b_01aab_odBoxOk 8
      ⟨679, 711, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_93 :
    b6r6b_01aab_odBoxOk 8
      ⟨1422, 1479, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_94 :
    b6r6b_01aab_odBoxOk 8
      ⟨1479, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 8
      48 1
      239 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 8
      48 1
      9 1 (b6r6b_01aab_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_59 <|
  hr
private theorem b6r6b_01aab_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 8
      48 1
      239 16 b6r6b_01aab_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od8_94 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r6b_01aab_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 8
      48 1
      9 1 b6r6b_01aab_od8_boxes = true :=
  b6r6b_01aab_od8_ok_s0 <|
  b6r6b_01aab_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
