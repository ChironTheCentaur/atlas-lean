/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Odd Chunk 8 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_od8_0 :
    sms2_00_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_1 :
    sms2_00_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_2 :
    sms2_00_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_3 :
    sms2_00_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_4 :
    sms2_00_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_5 :
    sms2_00_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_6 :
    sms2_00_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_7 :
    sms2_00_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_8 :
    sms2_00_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_9 :
    sms2_00_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_10 :
    sms2_00_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_11 :
    sms2_00_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_12 :
    sms2_00_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_13 :
    sms2_00_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_14 :
    sms2_00_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_15 :
    sms2_00_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_16 :
    sms2_00_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_17 :
    sms2_00_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_18 :
    sms2_00_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_19 :
    sms2_00_odBoxOk 8
      ⟨324, 325, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_20 :
    sms2_00_odBoxOk 8
      ⟨325, 326, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_21 :
    sms2_00_odBoxOk 8
      ⟨326, 327, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_22 :
    sms2_00_odBoxOk 8
      ⟨327, 328, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_23 :
    sms2_00_odBoxOk 8
      ⟨328, 329, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_24 :
    sms2_00_odBoxOk 8
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_25 :
    sms2_00_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_26 :
    sms2_00_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_27 :
    sms2_00_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_28 :
    sms2_00_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_29 :
    sms2_00_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_30 :
    sms2_00_odBoxOk 8
      ⟨335, 336, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_31 :
    sms2_00_odBoxOk 8
      ⟨168, 169, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_32 :
    sms2_00_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_33 :
    sms2_00_odBoxOk 8
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_34 :
    sms2_00_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_35 :
    sms2_00_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_36 :
    sms2_00_odBoxOk 8
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_37 :
    sms2_00_odBoxOk 8
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_38 :
    sms2_00_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_39 :
    sms2_00_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_40 :
    sms2_00_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_41 :
    sms2_00_odBoxOk 8
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_42 :
    sms2_00_odBoxOk 8
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_43 :
    sms2_00_odBoxOk 8
      ⟨180, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_44 :
    sms2_00_odBoxOk 8
      ⟨181, 182, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_45 :
    sms2_00_odBoxOk 8
      ⟨91, 92, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_46 :
    sms2_00_odBoxOk 8
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_47 :
    sms2_00_odBoxOk 8
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_48 :
    sms2_00_odBoxOk 8
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_49 :
    sms2_00_odBoxOk 8
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_50 :
    sms2_00_odBoxOk 8
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_51 :
    sms2_00_odBoxOk 8
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_52 :
    sms2_00_odBoxOk 8
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_53 :
    sms2_00_odBoxOk 8
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_54 :
    sms2_00_odBoxOk 8
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_55 :
    sms2_00_odBoxOk 8
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_56 :
    sms2_00_odBoxOk 8
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_57 :
    sms2_00_odBoxOk 8
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_58 :
    sms2_00_odBoxOk 8
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_59 :
    sms2_00_odBoxOk 8
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_60 :
    sms2_00_odBoxOk 8
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_61 :
    sms2_00_odBoxOk 8
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_62 :
    sms2_00_odBoxOk 8
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_63 :
    sms2_00_odBoxOk 8
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_64 :
    sms2_00_odBoxOk 8
      ⟨110, 111, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_65 :
    sms2_00_odBoxOk 8
      ⟨111, 113, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_66 :
    sms2_00_odBoxOk 8
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_67 :
    sms2_00_odBoxOk 8
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_68 :
    sms2_00_odBoxOk 8
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_69 :
    sms2_00_odBoxOk 8
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_70 :
    sms2_00_odBoxOk 8
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_71 :
    sms2_00_odBoxOk 8
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_72 :
    sms2_00_odBoxOk 8
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_73 :
    sms2_00_odBoxOk 8
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_74 :
    sms2_00_odBoxOk 8
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_75 :
    sms2_00_odBoxOk 8
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_76 :
    sms2_00_odBoxOk 8
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_77 :
    sms2_00_odBoxOk 8
      ⟨135, 137, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_78 :
    sms2_00_odBoxOk 8
      ⟨137, 139, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_79 :
    sms2_00_odBoxOk 8
      ⟨139, 143, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_80 :
    sms2_00_odBoxOk 8
      ⟨143, 147, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_81 :
    sms2_00_odBoxOk 8
      ⟨147, 151, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_82 :
    sms2_00_odBoxOk 8
      ⟨151, 155, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_83 :
    sms2_00_odBoxOk 8
      ⟨155, 159, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_84 :
    sms2_00_odBoxOk 8
      ⟨159, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_85 :
    sms2_00_odBoxOk 8
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_86 :
    sms2_00_odBoxOk 8
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_87 :
    sms2_00_odBoxOk 8
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_88 :
    sms2_00_odBoxOk 8
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_89 :
    sms2_00_odBoxOk 8
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_90 :
    sms2_00_odBoxOk 8
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_91 :
    sms2_00_odBoxOk 8
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_92 :
    sms2_00_odBoxOk 8
      ⟨191, 199, 8, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_93 :
    sms2_00_odBoxOk 8
      ⟨199, 207, 8, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_94 :
    sms2_00_odBoxOk 8
      ⟨207, 215, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_95 :
    sms2_00_odBoxOk 8
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_96 :
    sms2_00_odBoxOk 8
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_97 :
    sms2_00_odBoxOk 8
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_98 :
    sms2_00_odBoxOk 8
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_99 :
    sms2_00_odBoxOk 8
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_100 :
    sms2_00_odBoxOk 8
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_101 :
    sms2_00_odBoxOk 8
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_102 :
    sms2_00_odBoxOk 8
      ⟨271, 279, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_103 :
    sms2_00_odBoxOk 8
      ⟨279, 287, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_104 :
    sms2_00_odBoxOk 8
      ⟨287, 295, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_105 :
    sms2_00_odBoxOk 8
      ⟨295, 303, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_106 :
    sms2_00_odBoxOk 8
      ⟨303, 319, 8, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_107 :
    sms2_00_odBoxOk 8
      ⟨319, 335, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_108 :
    sms2_00_odBoxOk 8
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_109 :
    sms2_00_odBoxOk 8
      ⟨351, 367, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_110 :
    sms2_00_odBoxOk 8
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 8
      48 1
      106 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 8
      48 1
      9 1 (sms2_00_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_59 <|
  hr
private theorem sms2_00_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 8
      48 1
      106 8 sms2_00_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od8_110 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms2_00_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 8
      48 1
      9 1 sms2_00_od8_boxes = true :=
  sms2_00_od8_ok_s0 <|
  sms2_00_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
