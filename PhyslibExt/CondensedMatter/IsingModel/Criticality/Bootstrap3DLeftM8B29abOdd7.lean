/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B29abCore

/-!
# Mixed Odd Chunk 7 for `[0.516,0.517]x[1.34625,1.3475]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m8b_29ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_29ab_od7_0 :
    m8b_29ab_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_1 :
    m8b_29ab_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_2 :
    m8b_29ab_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_3 :
    m8b_29ab_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_4 :
    m8b_29ab_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_5 :
    m8b_29ab_odBoxOk 7
      ⟨133, 134, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_6 :
    m8b_29ab_odBoxOk 7
      ⟨268, 269, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_7 :
    m8b_29ab_odBoxOk 7
      ⟨269, 270, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_8 :
    m8b_29ab_odBoxOk 7
      ⟨270, 271, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_9 :
    m8b_29ab_odBoxOk 7
      ⟨271, 272, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_10 :
    m8b_29ab_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_11 :
    m8b_29ab_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_12 :
    m8b_29ab_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_13 :
    m8b_29ab_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_14 :
    m8b_29ab_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_15 :
    m8b_29ab_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_16 :
    m8b_29ab_odBoxOk 7
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_17 :
    m8b_29ab_odBoxOk 7
      ⟨279, 280, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_18 :
    m8b_29ab_odBoxOk 7
      ⟨280, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_19 :
    m8b_29ab_odBoxOk 7
      ⟨281, 283, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_20 :
    m8b_29ab_odBoxOk 7
      ⟨283, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_21 :
    m8b_29ab_odBoxOk 7
      ⟨285, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_22 :
    m8b_29ab_odBoxOk 7
      ⟨287, 289, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_23 :
    m8b_29ab_odBoxOk 7
      ⟨289, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_24 :
    m8b_29ab_odBoxOk 7
      ⟨291, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_25 :
    m8b_29ab_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_26 :
    m8b_29ab_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_27 :
    m8b_29ab_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_28 :
    m8b_29ab_odBoxOk 7
      ⟨299, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_29 :
    m8b_29ab_odBoxOk 7
      ⟨301, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_30 :
    m8b_29ab_odBoxOk 7
      ⟨303, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_31 :
    m8b_29ab_odBoxOk 7
      ⟨305, 309, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_32 :
    m8b_29ab_odBoxOk 7
      ⟨309, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_33 :
    m8b_29ab_odBoxOk 7
      ⟨313, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_34 :
    m8b_29ab_odBoxOk 7
      ⟨317, 321, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_35 :
    m8b_29ab_odBoxOk 7
      ⟨321, 325, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_36 :
    m8b_29ab_odBoxOk 7
      ⟨325, 329, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_37 :
    m8b_29ab_odBoxOk 7
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_38 :
    m8b_29ab_odBoxOk 7
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_39 :
    m8b_29ab_odBoxOk 7
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_40 :
    m8b_29ab_odBoxOk 7
      ⟨341, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_41 :
    m8b_29ab_odBoxOk 7
      ⟨345, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_42 :
    m8b_29ab_odBoxOk 7
      ⟨349, 353, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_43 :
    m8b_29ab_odBoxOk 7
      ⟨353, 357, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_44 :
    m8b_29ab_odBoxOk 7
      ⟨357, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_45 :
    m8b_29ab_odBoxOk 7
      ⟨361, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_46 :
    m8b_29ab_odBoxOk 7
      ⟨365, 373, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_47 :
    m8b_29ab_odBoxOk 7
      ⟨373, 381, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_48 :
    m8b_29ab_odBoxOk 7
      ⟨381, 389, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_49 :
    m8b_29ab_odBoxOk 7
      ⟨389, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_50 :
    m8b_29ab_odBoxOk 7
      ⟨397, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_51 :
    m8b_29ab_odBoxOk 7
      ⟨405, 413, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_52 :
    m8b_29ab_odBoxOk 7
      ⟨413, 421, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_53 :
    m8b_29ab_odBoxOk 7
      ⟨421, 429, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_54 :
    m8b_29ab_odBoxOk 7
      ⟨429, 437, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_55 :
    m8b_29ab_odBoxOk 7
      ⟨437, 445, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_56 :
    m8b_29ab_odBoxOk 7
      ⟨445, 453, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_57 :
    m8b_29ab_odBoxOk 7
      ⟨453, 461, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_58 :
    m8b_29ab_odBoxOk 7
      ⟨461, 469, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_59 :
    m8b_29ab_odBoxOk 7
      ⟨469, 485, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_60 :
    m8b_29ab_odBoxOk 7
      ⟨485, 501, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_61 :
    m8b_29ab_odBoxOk 7
      ⟨501, 517, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_62 :
    m8b_29ab_odBoxOk 7
      ⟨517, 533, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_63 :
    m8b_29ab_odBoxOk 7
      ⟨533, 549, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_64 :
    m8b_29ab_odBoxOk 7
      ⟨549, 565, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_65 :
    m8b_29ab_odBoxOk 7
      ⟨565, 581, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_66 :
    m8b_29ab_odBoxOk 7
      ⟨581, 597, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_67 :
    m8b_29ab_odBoxOk 7
      ⟨597, 613, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_68 :
    m8b_29ab_odBoxOk 7
      ⟨613, 629, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_69 :
    m8b_29ab_odBoxOk 7
      ⟨629, 661, 32, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_70 :
    m8b_29ab_odBoxOk 7
      ⟨661, 693, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_71 :
    m8b_29ab_odBoxOk 7
      ⟨693, 725, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_72 :
    m8b_29ab_odBoxOk 7
      ⟨725, 757, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_73 :
    m8b_29ab_odBoxOk 7
      ⟨757, 789, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_74 :
    m8b_29ab_odBoxOk 7
      ⟨789, 821, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_75 :
    m8b_29ab_odBoxOk 7
      ⟨821, 853, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_76 :
    m8b_29ab_odBoxOk 7
      ⟨853, 885, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_77 :
    m8b_29ab_odBoxOk 7
      ⟨885, 917, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_78 :
    m8b_29ab_odBoxOk 7
      ⟨917, 949, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_79 :
    m8b_29ab_odBoxOk 7
      ⟨949, 1013, 32, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_80 :
    m8b_29ab_odBoxOk 7
      ⟨1013, 1077, 32, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_81 :
    m8b_29ab_odBoxOk 7
      ⟨1077, 1141, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_82 :
    m8b_29ab_odBoxOk 7
      ⟨1141, 1205, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_83 :
    m8b_29ab_odBoxOk 7
      ⟨1205, 1269, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_84 :
    m8b_29ab_odBoxOk 7
      ⟨1269, 1333, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_85 :
    m8b_29ab_odBoxOk 7
      ⟨1333, 1397, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_86 :
    m8b_29ab_odBoxOk 7
      ⟨1397, 1461, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_87 :
    m8b_29ab_odBoxOk 7
      ⟨1461, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ab_pPos m8b_29ab_pNeg m8b_29ab_pPosCol m8b_29ab_pNegCol
      2064 2068 5385 5390 4000 7
      48 1
      485 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ab_pPos m8b_29ab_pNeg m8b_29ab_pPosCol m8b_29ab_pNegCol
      2064 2068 5385 5390 4000 7
      48 1
      8 1 (m8b_29ab_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_59 <|
  hr
private theorem m8b_29ab_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ab_pPos m8b_29ab_pNeg m8b_29ab_pPosCol m8b_29ab_pNegCol
      2064 2068 5385 5390 4000 7
      48 1
      485 32 m8b_29ab_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od7_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_29ab_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ab_pPos m8b_29ab_pNeg m8b_29ab_pPosCol m8b_29ab_pNegCol
      2064 2068 5385 5390 4000 7
      48 1
      8 1 m8b_29ab_od7_boxes = true :=
  m8b_29ab_od7_ok_s0 <|
  m8b_29ab_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
