/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B00abCore

/-!
# Mixed Odd Chunk 7 for `[0.517,0.5184]x[1.2615,1.263]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b3b_00ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_00ab_od7_0 :
    b3b_00ab_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_1 :
    b3b_00ab_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_2 :
    b3b_00ab_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_3 :
    b3b_00ab_odBoxOk 7
      ⟨132, 133, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_4 :
    b3b_00ab_odBoxOk 7
      ⟨266, 267, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_5 :
    b3b_00ab_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_6 :
    b3b_00ab_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_7 :
    b3b_00ab_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_8 :
    b3b_00ab_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_9 :
    b3b_00ab_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_10 :
    b3b_00ab_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_11 :
    b3b_00ab_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_12 :
    b3b_00ab_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_13 :
    b3b_00ab_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_14 :
    b3b_00ab_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_15 :
    b3b_00ab_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_16 :
    b3b_00ab_odBoxOk 7
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_17 :
    b3b_00ab_odBoxOk 7
      ⟨279, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_18 :
    b3b_00ab_odBoxOk 7
      ⟨281, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_19 :
    b3b_00ab_odBoxOk 7
      ⟨283, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_20 :
    b3b_00ab_odBoxOk 7
      ⟨285, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_21 :
    b3b_00ab_odBoxOk 7
      ⟨287, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_22 :
    b3b_00ab_odBoxOk 7
      ⟨289, 291, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_23 :
    b3b_00ab_odBoxOk 7
      ⟨291, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_24 :
    b3b_00ab_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_25 :
    b3b_00ab_odBoxOk 7
      ⟨295, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_26 :
    b3b_00ab_odBoxOk 7
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_27 :
    b3b_00ab_odBoxOk 7
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_28 :
    b3b_00ab_odBoxOk 7
      ⟨301, 305, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_29 :
    b3b_00ab_odBoxOk 7
      ⟨305, 309, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_30 :
    b3b_00ab_odBoxOk 7
      ⟨309, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_31 :
    b3b_00ab_odBoxOk 7
      ⟨313, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_32 :
    b3b_00ab_odBoxOk 7
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_33 :
    b3b_00ab_odBoxOk 7
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_34 :
    b3b_00ab_odBoxOk 7
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_35 :
    b3b_00ab_odBoxOk 7
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_36 :
    b3b_00ab_odBoxOk 7
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_37 :
    b3b_00ab_odBoxOk 7
      ⟨337, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_38 :
    b3b_00ab_odBoxOk 7
      ⟨341, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_39 :
    b3b_00ab_odBoxOk 7
      ⟨345, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_40 :
    b3b_00ab_odBoxOk 7
      ⟨349, 353, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_41 :
    b3b_00ab_odBoxOk 7
      ⟨353, 357, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_42 :
    b3b_00ab_odBoxOk 7
      ⟨357, 365, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_43 :
    b3b_00ab_odBoxOk 7
      ⟨365, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_44 :
    b3b_00ab_odBoxOk 7
      ⟨373, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_45 :
    b3b_00ab_odBoxOk 7
      ⟨381, 389, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_46 :
    b3b_00ab_odBoxOk 7
      ⟨389, 397, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_47 :
    b3b_00ab_odBoxOk 7
      ⟨397, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_48 :
    b3b_00ab_odBoxOk 7
      ⟨405, 413, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_49 :
    b3b_00ab_odBoxOk 7
      ⟨413, 421, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_50 :
    b3b_00ab_odBoxOk 7
      ⟨421, 429, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_51 :
    b3b_00ab_odBoxOk 7
      ⟨429, 437, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_52 :
    b3b_00ab_odBoxOk 7
      ⟨437, 445, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_53 :
    b3b_00ab_odBoxOk 7
      ⟨445, 453, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_54 :
    b3b_00ab_odBoxOk 7
      ⟨453, 461, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_55 :
    b3b_00ab_odBoxOk 7
      ⟨461, 477, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_56 :
    b3b_00ab_odBoxOk 7
      ⟨477, 493, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_57 :
    b3b_00ab_odBoxOk 7
      ⟨493, 509, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_58 :
    b3b_00ab_odBoxOk 7
      ⟨509, 525, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_59 :
    b3b_00ab_odBoxOk 7
      ⟨525, 541, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_60 :
    b3b_00ab_odBoxOk 7
      ⟨541, 557, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_61 :
    b3b_00ab_odBoxOk 7
      ⟨557, 573, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_62 :
    b3b_00ab_odBoxOk 7
      ⟨573, 589, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_63 :
    b3b_00ab_odBoxOk 7
      ⟨589, 605, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_64 :
    b3b_00ab_odBoxOk 7
      ⟨605, 621, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_65 :
    b3b_00ab_odBoxOk 7
      ⟨621, 637, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_66 :
    b3b_00ab_odBoxOk 7
      ⟨637, 653, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_67 :
    b3b_00ab_odBoxOk 7
      ⟨653, 669, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_68 :
    b3b_00ab_odBoxOk 7
      ⟨669, 701, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_69 :
    b3b_00ab_odBoxOk 7
      ⟨701, 733, 32, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_70 :
    b3b_00ab_odBoxOk 7
      ⟨733, 765, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_71 :
    b3b_00ab_odBoxOk 7
      ⟨765, 797, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_72 :
    b3b_00ab_odBoxOk 7
      ⟨797, 829, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_73 :
    b3b_00ab_odBoxOk 7
      ⟨829, 861, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_74 :
    b3b_00ab_odBoxOk 7
      ⟨861, 893, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_75 :
    b3b_00ab_odBoxOk 7
      ⟨893, 925, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_76 :
    b3b_00ab_odBoxOk 7
      ⟨925, 957, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_77 :
    b3b_00ab_odBoxOk 7
      ⟨957, 989, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_78 :
    b3b_00ab_odBoxOk 7
      ⟨989, 1021, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_79 :
    b3b_00ab_odBoxOk 7
      ⟨1021, 1053, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_80 :
    b3b_00ab_odBoxOk 7
      ⟨1053, 1085, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_81 :
    b3b_00ab_odBoxOk 7
      ⟨1085, 1149, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_82 :
    b3b_00ab_odBoxOk 7
      ⟨1149, 1213, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_83 :
    b3b_00ab_odBoxOk 7
      ⟨1213, 1277, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_84 :
    b3b_00ab_odBoxOk 7
      ⟨1277, 1341, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_85 :
    b3b_00ab_odBoxOk 7
      ⟨1341, 1405, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_86 :
    b3b_00ab_odBoxOk 7
      ⟨1405, 1469, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_87 :
    b3b_00ab_odBoxOk 7
      ⟨1469, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 7
      48 1
      541 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 7
      48 1
      8 1 (b3b_00ab_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_59 <|
  hr
private theorem b3b_00ab_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 7
      48 1
      541 32 b3b_00ab_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od7_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_00ab_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 7
      48 1
      8 1 b3b_00ab_od7_boxes = true :=
  b3b_00ab_od7_ok_s0 <|
  b3b_00ab_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
