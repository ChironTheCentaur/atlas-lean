/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaCore

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.514625]x[1.21125,1.2125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7a_20abba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_20abba_od7_0 :
    m7a_20abba_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_1 :
    m7a_20abba_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_2 :
    m7a_20abba_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_3 :
    m7a_20abba_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_4 :
    m7a_20abba_odBoxOk 7
      ⟨133, 134, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_5 :
    m7a_20abba_odBoxOk 7
      ⟨134, 135, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_6 :
    m7a_20abba_odBoxOk 7
      ⟨270, 271, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_7 :
    m7a_20abba_odBoxOk 7
      ⟨271, 272, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_8 :
    m7a_20abba_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_9 :
    m7a_20abba_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_10 :
    m7a_20abba_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_11 :
    m7a_20abba_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_12 :
    m7a_20abba_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_13 :
    m7a_20abba_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_14 :
    m7a_20abba_odBoxOk 7
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_15 :
    m7a_20abba_odBoxOk 7
      ⟨279, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_16 :
    m7a_20abba_odBoxOk 7
      ⟨281, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_17 :
    m7a_20abba_odBoxOk 7
      ⟨283, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_18 :
    m7a_20abba_odBoxOk 7
      ⟨285, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_19 :
    m7a_20abba_odBoxOk 7
      ⟨287, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_20 :
    m7a_20abba_odBoxOk 7
      ⟨289, 291, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_21 :
    m7a_20abba_odBoxOk 7
      ⟨291, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_22 :
    m7a_20abba_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_23 :
    m7a_20abba_odBoxOk 7
      ⟨295, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_24 :
    m7a_20abba_odBoxOk 7
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_25 :
    m7a_20abba_odBoxOk 7
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_26 :
    m7a_20abba_odBoxOk 7
      ⟨301, 305, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_27 :
    m7a_20abba_odBoxOk 7
      ⟨305, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_28 :
    m7a_20abba_odBoxOk 7
      ⟨309, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_29 :
    m7a_20abba_odBoxOk 7
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_30 :
    m7a_20abba_odBoxOk 7
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_31 :
    m7a_20abba_odBoxOk 7
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_32 :
    m7a_20abba_odBoxOk 7
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_33 :
    m7a_20abba_odBoxOk 7
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_34 :
    m7a_20abba_odBoxOk 7
      ⟨333, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_35 :
    m7a_20abba_odBoxOk 7
      ⟨337, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_36 :
    m7a_20abba_odBoxOk 7
      ⟨341, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_37 :
    m7a_20abba_odBoxOk 7
      ⟨345, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_38 :
    m7a_20abba_odBoxOk 7
      ⟨349, 357, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_39 :
    m7a_20abba_odBoxOk 7
      ⟨357, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_40 :
    m7a_20abba_odBoxOk 7
      ⟨365, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_41 :
    m7a_20abba_odBoxOk 7
      ⟨373, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_42 :
    m7a_20abba_odBoxOk 7
      ⟨381, 389, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_43 :
    m7a_20abba_odBoxOk 7
      ⟨389, 397, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_44 :
    m7a_20abba_odBoxOk 7
      ⟨397, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_45 :
    m7a_20abba_odBoxOk 7
      ⟨405, 413, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_46 :
    m7a_20abba_odBoxOk 7
      ⟨413, 421, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_47 :
    m7a_20abba_odBoxOk 7
      ⟨421, 429, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_48 :
    m7a_20abba_odBoxOk 7
      ⟨429, 437, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_49 :
    m7a_20abba_odBoxOk 7
      ⟨437, 445, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_50 :
    m7a_20abba_odBoxOk 7
      ⟨445, 461, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_51 :
    m7a_20abba_odBoxOk 7
      ⟨461, 477, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_52 :
    m7a_20abba_odBoxOk 7
      ⟨477, 493, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_53 :
    m7a_20abba_odBoxOk 7
      ⟨493, 509, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_54 :
    m7a_20abba_odBoxOk 7
      ⟨509, 525, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_55 :
    m7a_20abba_odBoxOk 7
      ⟨525, 541, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_56 :
    m7a_20abba_odBoxOk 7
      ⟨541, 557, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_57 :
    m7a_20abba_odBoxOk 7
      ⟨557, 573, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_58 :
    m7a_20abba_odBoxOk 7
      ⟨573, 589, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_59 :
    m7a_20abba_odBoxOk 7
      ⟨589, 605, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_60 :
    m7a_20abba_odBoxOk 7
      ⟨605, 621, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_61 :
    m7a_20abba_odBoxOk 7
      ⟨621, 637, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_62 :
    m7a_20abba_odBoxOk 7
      ⟨637, 669, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_63 :
    m7a_20abba_odBoxOk 7
      ⟨669, 701, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_64 :
    m7a_20abba_odBoxOk 7
      ⟨701, 733, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_65 :
    m7a_20abba_odBoxOk 7
      ⟨733, 765, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_66 :
    m7a_20abba_odBoxOk 7
      ⟨765, 797, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_67 :
    m7a_20abba_odBoxOk 7
      ⟨797, 829, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_68 :
    m7a_20abba_odBoxOk 7
      ⟨829, 861, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_69 :
    m7a_20abba_odBoxOk 7
      ⟨861, 893, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_70 :
    m7a_20abba_odBoxOk 7
      ⟨893, 925, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_71 :
    m7a_20abba_odBoxOk 7
      ⟨925, 957, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_72 :
    m7a_20abba_odBoxOk 7
      ⟨957, 989, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_73 :
    m7a_20abba_odBoxOk 7
      ⟨989, 1021, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_74 :
    m7a_20abba_odBoxOk 7
      ⟨1021, 1085, 32, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_75 :
    m7a_20abba_odBoxOk 7
      ⟨1085, 1149, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_76 :
    m7a_20abba_odBoxOk 7
      ⟨1149, 1213, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_77 :
    m7a_20abba_odBoxOk 7
      ⟨1213, 1277, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_78 :
    m7a_20abba_odBoxOk 7
      ⟨1277, 1341, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_79 :
    m7a_20abba_odBoxOk 7
      ⟨1341, 1405, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_80 :
    m7a_20abba_odBoxOk 7
      ⟨1405, 1469, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_81 :
    m7a_20abba_odBoxOk 7
      ⟨1469, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_pPos m7a_20abba_pNeg m7a_20abba_pPosCol m7a_20abba_pNegCol
      4114 4117 9690 9700 8000 7
      48 1
      605 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_pPos m7a_20abba_pNeg m7a_20abba_pPosCol m7a_20abba_pNegCol
      4114 4117 9690 9700 8000 7
      48 1
      8 1 (m7a_20abba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_59 <|
  hr
private theorem m7a_20abba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_pPos m7a_20abba_pNeg m7a_20abba_pPosCol m7a_20abba_pNegCol
      4114 4117 9690 9700 8000 7
      48 1
      605 32 m7a_20abba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od7_81 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_20abba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_pPos m7a_20abba_pNeg m7a_20abba_pPosCol m7a_20abba_pNegCol
      4114 4117 9690 9700 8000 7
      48 1
      8 1 m7a_20abba_od7_boxes = true :=
  m7a_20abba_od7_ok_s0 <|
  m7a_20abba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
