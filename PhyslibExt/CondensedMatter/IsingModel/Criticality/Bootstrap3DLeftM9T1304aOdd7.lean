/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1304aCore

/-!
# Mixed Odd Chunk 7 for `[0.516,0.5165]x[1.408,1.4085]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t13_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_04a_od7_0 :
    m9t13_04a_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_1 :
    m9t13_04a_odBoxOk 7
      ⟨129, 130, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_2 :
    m9t13_04a_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_3 :
    m9t13_04a_odBoxOk 7
      ⟨131, 132, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_4 :
    m9t13_04a_odBoxOk 7
      ⟨132, 133, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_5 :
    m9t13_04a_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_6 :
    m9t13_04a_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_7 :
    m9t13_04a_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_8 :
    m9t13_04a_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_9 :
    m9t13_04a_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_10 :
    m9t13_04a_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_11 :
    m9t13_04a_odBoxOk 7
      ⟨272, 273, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_12 :
    m9t13_04a_odBoxOk 7
      ⟨273, 274, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_13 :
    m9t13_04a_odBoxOk 7
      ⟨274, 275, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_14 :
    m9t13_04a_odBoxOk 7
      ⟨275, 276, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_15 :
    m9t13_04a_odBoxOk 7
      ⟨276, 277, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_16 :
    m9t13_04a_odBoxOk 7
      ⟨277, 278, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_17 :
    m9t13_04a_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_18 :
    m9t13_04a_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_19 :
    m9t13_04a_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_20 :
    m9t13_04a_odBoxOk 7
      ⟨281, 282, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_21 :
    m9t13_04a_odBoxOk 7
      ⟨282, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_22 :
    m9t13_04a_odBoxOk 7
      ⟨283, 284, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_23 :
    m9t13_04a_odBoxOk 7
      ⟨284, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_24 :
    m9t13_04a_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_25 :
    m9t13_04a_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_26 :
    m9t13_04a_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_27 :
    m9t13_04a_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_28 :
    m9t13_04a_odBoxOk 7
      ⟨289, 290, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_29 :
    m9t13_04a_odBoxOk 7
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_30 :
    m9t13_04a_odBoxOk 7
      ⟨291, 292, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_31 :
    m9t13_04a_odBoxOk 7
      ⟨292, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_32 :
    m9t13_04a_odBoxOk 7
      ⟨293, 295, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_33 :
    m9t13_04a_odBoxOk 7
      ⟨295, 297, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_34 :
    m9t13_04a_odBoxOk 7
      ⟨297, 299, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_35 :
    m9t13_04a_odBoxOk 7
      ⟨299, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_36 :
    m9t13_04a_odBoxOk 7
      ⟨301, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_37 :
    m9t13_04a_odBoxOk 7
      ⟨303, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_38 :
    m9t13_04a_odBoxOk 7
      ⟨305, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_39 :
    m9t13_04a_odBoxOk 7
      ⟨307, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_40 :
    m9t13_04a_odBoxOk 7
      ⟨309, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_41 :
    m9t13_04a_odBoxOk 7
      ⟨311, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_42 :
    m9t13_04a_odBoxOk 7
      ⟨313, 317, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_43 :
    m9t13_04a_odBoxOk 7
      ⟨317, 321, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_44 :
    m9t13_04a_odBoxOk 7
      ⟨321, 325, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_45 :
    m9t13_04a_odBoxOk 7
      ⟨325, 329, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_46 :
    m9t13_04a_odBoxOk 7
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_47 :
    m9t13_04a_odBoxOk 7
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_48 :
    m9t13_04a_odBoxOk 7
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_49 :
    m9t13_04a_odBoxOk 7
      ⟨341, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_50 :
    m9t13_04a_odBoxOk 7
      ⟨345, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_51 :
    m9t13_04a_odBoxOk 7
      ⟨349, 357, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_52 :
    m9t13_04a_odBoxOk 7
      ⟨357, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_53 :
    m9t13_04a_odBoxOk 7
      ⟨365, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_54 :
    m9t13_04a_odBoxOk 7
      ⟨373, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_55 :
    m9t13_04a_odBoxOk 7
      ⟨381, 389, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_56 :
    m9t13_04a_odBoxOk 7
      ⟨389, 397, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_57 :
    m9t13_04a_odBoxOk 7
      ⟨397, 405, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_58 :
    m9t13_04a_odBoxOk 7
      ⟨405, 413, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_59 :
    m9t13_04a_odBoxOk 7
      ⟨413, 429, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_60 :
    m9t13_04a_odBoxOk 7
      ⟨429, 445, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_61 :
    m9t13_04a_odBoxOk 7
      ⟨445, 461, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_62 :
    m9t13_04a_odBoxOk 7
      ⟨461, 477, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_63 :
    m9t13_04a_odBoxOk 7
      ⟨477, 493, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_64 :
    m9t13_04a_odBoxOk 7
      ⟨493, 509, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_65 :
    m9t13_04a_odBoxOk 7
      ⟨509, 525, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_66 :
    m9t13_04a_odBoxOk 7
      ⟨525, 541, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_67 :
    m9t13_04a_odBoxOk 7
      ⟨541, 573, 32, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_68 :
    m9t13_04a_odBoxOk 7
      ⟨573, 605, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_69 :
    m9t13_04a_odBoxOk 7
      ⟨605, 637, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_70 :
    m9t13_04a_odBoxOk 7
      ⟨637, 669, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_71 :
    m9t13_04a_odBoxOk 7
      ⟨669, 701, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_72 :
    m9t13_04a_odBoxOk 7
      ⟨701, 733, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_73 :
    m9t13_04a_odBoxOk 7
      ⟨733, 765, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_74 :
    m9t13_04a_odBoxOk 7
      ⟨765, 797, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_75 :
    m9t13_04a_odBoxOk 7
      ⟨797, 829, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_76 :
    m9t13_04a_odBoxOk 7
      ⟨829, 893, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_77 :
    m9t13_04a_odBoxOk 7
      ⟨893, 957, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_78 :
    m9t13_04a_odBoxOk 7
      ⟨957, 1021, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_79 :
    m9t13_04a_odBoxOk 7
      ⟨1021, 1085, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_80 :
    m9t13_04a_odBoxOk 7
      ⟨1085, 1149, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_81 :
    m9t13_04a_odBoxOk 7
      ⟨1149, 1213, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_82 :
    m9t13_04a_odBoxOk 7
      ⟨1213, 1277, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_83 :
    m9t13_04a_odBoxOk 7
      ⟨1277, 1341, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_84 :
    m9t13_04a_odBoxOk 7
      ⟨1341, 1405, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_85 :
    m9t13_04a_odBoxOk 7
      ⟨1405, 1533, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_86 :
    m9t13_04a_odBoxOk 7
      ⟨1533, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04a_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04a_pPos m9t13_04a_pNeg m9t13_04a_pPosCol m9t13_04a_pNegCol
      1032 1033 2816 2817 2000 7
      48 1
      429 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04a_pPos m9t13_04a_pNeg m9t13_04a_pPosCol m9t13_04a_pNegCol
      1032 1033 2816 2817 2000 7
      48 1
      8 1 (m9t13_04a_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_59 <|
  hr
private theorem m9t13_04a_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04a_pPos m9t13_04a_pNeg m9t13_04a_pPosCol m9t13_04a_pNegCol
      1032 1033 2816 2817 2000 7
      48 1
      429 32 m9t13_04a_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04a_od7_86 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t13_04a_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04a_pPos m9t13_04a_pNeg m9t13_04a_pPosCol m9t13_04a_pNegCol
      1032 1033 2816 2817 2000 7
      48 1
      8 1 m9t13_04a_od7_boxes = true :=
  m9t13_04a_od7_ok_s0 <|
  m9t13_04a_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
