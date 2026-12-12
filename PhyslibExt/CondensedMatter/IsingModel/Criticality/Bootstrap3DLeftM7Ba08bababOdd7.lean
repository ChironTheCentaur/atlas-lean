/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababCore

/-!
# Mixed Odd Chunk 7 for `[0.512,0.512375]x[1.334375,1.335]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7ba_08babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08babab_od7_0 :
    m7ba_08babab_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_1 :
    m7ba_08babab_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_2 :
    m7ba_08babab_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_3 :
    m7ba_08babab_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_4 :
    m7ba_08babab_odBoxOk 7
      ⟨133, 134, 16, 40, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_5 :
    m7ba_08babab_odBoxOk 7
      ⟨268, 269, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_6 :
    m7ba_08babab_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_7 :
    m7ba_08babab_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_8 :
    m7ba_08babab_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_9 :
    m7ba_08babab_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_10 :
    m7ba_08babab_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_11 :
    m7ba_08babab_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_12 :
    m7ba_08babab_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_13 :
    m7ba_08babab_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_14 :
    m7ba_08babab_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_15 :
    m7ba_08babab_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_16 :
    m7ba_08babab_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_17 :
    m7ba_08babab_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_18 :
    m7ba_08babab_odBoxOk 7
      ⟨281, 282, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_19 :
    m7ba_08babab_odBoxOk 7
      ⟨282, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_20 :
    m7ba_08babab_odBoxOk 7
      ⟨283, 284, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_21 :
    m7ba_08babab_odBoxOk 7
      ⟨284, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_22 :
    m7ba_08babab_odBoxOk 7
      ⟨285, 286, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_23 :
    m7ba_08babab_odBoxOk 7
      ⟨286, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_24 :
    m7ba_08babab_odBoxOk 7
      ⟨287, 288, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_25 :
    m7ba_08babab_odBoxOk 7
      ⟨288, 289, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_26 :
    m7ba_08babab_odBoxOk 7
      ⟨289, 290, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_27 :
    m7ba_08babab_odBoxOk 7
      ⟨145, 146, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_28 :
    m7ba_08babab_odBoxOk 7
      ⟨146, 147, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_29 :
    m7ba_08babab_odBoxOk 7
      ⟨147, 148, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_30 :
    m7ba_08babab_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_31 :
    m7ba_08babab_odBoxOk 7
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_32 :
    m7ba_08babab_odBoxOk 7
      ⟨150, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_33 :
    m7ba_08babab_odBoxOk 7
      ⟨151, 152, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_34 :
    m7ba_08babab_odBoxOk 7
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_35 :
    m7ba_08babab_odBoxOk 7
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_36 :
    m7ba_08babab_odBoxOk 7
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_37 :
    m7ba_08babab_odBoxOk 7
      ⟨155, 157, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_38 :
    m7ba_08babab_odBoxOk 7
      ⟨157, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_39 :
    m7ba_08babab_odBoxOk 7
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_40 :
    m7ba_08babab_odBoxOk 7
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_41 :
    m7ba_08babab_odBoxOk 7
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_42 :
    m7ba_08babab_odBoxOk 7
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_43 :
    m7ba_08babab_odBoxOk 7
      ⟨167, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_44 :
    m7ba_08babab_odBoxOk 7
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_45 :
    m7ba_08babab_odBoxOk 7
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_46 :
    m7ba_08babab_odBoxOk 7
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_47 :
    m7ba_08babab_odBoxOk 7
      ⟨175, 179, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_48 :
    m7ba_08babab_odBoxOk 7
      ⟨179, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_49 :
    m7ba_08babab_odBoxOk 7
      ⟨183, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_50 :
    m7ba_08babab_odBoxOk 7
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_51 :
    m7ba_08babab_odBoxOk 7
      ⟨191, 195, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_52 :
    m7ba_08babab_odBoxOk 7
      ⟨195, 199, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_53 :
    m7ba_08babab_odBoxOk 7
      ⟨199, 203, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_54 :
    m7ba_08babab_odBoxOk 7
      ⟨203, 207, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_55 :
    m7ba_08babab_odBoxOk 7
      ⟨207, 211, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_56 :
    m7ba_08babab_odBoxOk 7
      ⟨211, 215, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_57 :
    m7ba_08babab_odBoxOk 7
      ⟨215, 219, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_58 :
    m7ba_08babab_odBoxOk 7
      ⟨219, 227, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_59 :
    m7ba_08babab_odBoxOk 7
      ⟨227, 235, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_60 :
    m7ba_08babab_odBoxOk 7
      ⟨235, 243, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_61 :
    m7ba_08babab_odBoxOk 7
      ⟨243, 251, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_62 :
    m7ba_08babab_odBoxOk 7
      ⟨251, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_63 :
    m7ba_08babab_odBoxOk 7
      ⟨259, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_64 :
    m7ba_08babab_odBoxOk 7
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_65 :
    m7ba_08babab_odBoxOk 7
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_66 :
    m7ba_08babab_odBoxOk 7
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_67 :
    m7ba_08babab_odBoxOk 7
      ⟨291, 299, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_68 :
    m7ba_08babab_odBoxOk 7
      ⟨299, 307, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_69 :
    m7ba_08babab_odBoxOk 7
      ⟨307, 315, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_70 :
    m7ba_08babab_odBoxOk 7
      ⟨315, 323, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_71 :
    m7ba_08babab_odBoxOk 7
      ⟨323, 339, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_72 :
    m7ba_08babab_odBoxOk 7
      ⟨339, 355, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_73 :
    m7ba_08babab_odBoxOk 7
      ⟨355, 371, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_74 :
    m7ba_08babab_odBoxOk 7
      ⟨371, 387, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_75 :
    m7ba_08babab_odBoxOk 7
      ⟨387, 403, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_76 :
    m7ba_08babab_odBoxOk 7
      ⟨403, 419, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_77 :
    m7ba_08babab_odBoxOk 7
      ⟨419, 435, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_78 :
    m7ba_08babab_odBoxOk 7
      ⟨435, 451, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_79 :
    m7ba_08babab_odBoxOk 7
      ⟨451, 467, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_80 :
    m7ba_08babab_odBoxOk 7
      ⟨467, 483, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_81 :
    m7ba_08babab_odBoxOk 7
      ⟨483, 499, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_82 :
    m7ba_08babab_odBoxOk 7
      ⟨499, 515, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_83 :
    m7ba_08babab_odBoxOk 7
      ⟨515, 531, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_84 :
    m7ba_08babab_odBoxOk 7
      ⟨531, 563, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_85 :
    m7ba_08babab_odBoxOk 7
      ⟨563, 595, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_86 :
    m7ba_08babab_odBoxOk 7
      ⟨595, 627, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_87 :
    m7ba_08babab_odBoxOk 7
      ⟨627, 659, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_88 :
    m7ba_08babab_odBoxOk 7
      ⟨659, 691, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_89 :
    m7ba_08babab_odBoxOk 7
      ⟨691, 723, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_90 :
    m7ba_08babab_odBoxOk 7
      ⟨723, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_pPos m7ba_08babab_pNeg m7ba_08babab_pPosCol m7ba_08babab_pNegCol
      4096 4099 10675 10680 8000 7
      48 1
      235 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_pPos m7ba_08babab_pNeg m7ba_08babab_pPosCol m7ba_08babab_pNegCol
      4096 4099 10675 10680 8000 7
      48 1
      8 1 (m7ba_08babab_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_59 <|
  hr
private theorem m7ba_08babab_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_pPos m7ba_08babab_pNeg m7ba_08babab_pPosCol m7ba_08babab_pNegCol
      4096 4099 10675 10680 8000 7
      48 1
      235 16 m7ba_08babab_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_od7_90 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_08babab_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_pPos m7ba_08babab_pNeg m7ba_08babab_pPosCol m7ba_08babab_pNegCol
      4096 4099 10675 10680 8000 7
      48 1
      8 1 m7ba_08babab_od7_boxes = true :=
  m7ba_08babab_od7_ok_s0 <|
  m7ba_08babab_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
