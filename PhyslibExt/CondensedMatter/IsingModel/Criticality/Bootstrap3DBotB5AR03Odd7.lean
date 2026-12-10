/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Core

/-!
# Mixed Odd Chunk 7 for `[0.5177,0.5184]x[1.37925,1.380667]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b5ar_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_03_od7_0 :
    b5ar_03_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_1 :
    b5ar_03_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_2 :
    b5ar_03_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_3 :
    b5ar_03_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_4 :
    b5ar_03_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_5 :
    b5ar_03_odBoxOk 7
      ⟨133, 134, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_6 :
    b5ar_03_odBoxOk 7
      ⟨268, 269, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_7 :
    b5ar_03_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_8 :
    b5ar_03_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_9 :
    b5ar_03_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_10 :
    b5ar_03_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_11 :
    b5ar_03_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_12 :
    b5ar_03_odBoxOk 7
      ⟨274, 275, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_13 :
    b5ar_03_odBoxOk 7
      ⟨275, 276, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_14 :
    b5ar_03_odBoxOk 7
      ⟨276, 277, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_15 :
    b5ar_03_odBoxOk 7
      ⟨554, 555, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_16 :
    b5ar_03_odBoxOk 7
      ⟨555, 556, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_17 :
    b5ar_03_odBoxOk 7
      ⟨556, 557, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_18 :
    b5ar_03_odBoxOk 7
      ⟨557, 558, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_19 :
    b5ar_03_odBoxOk 7
      ⟨558, 559, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_20 :
    b5ar_03_odBoxOk 7
      ⟨559, 560, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_21 :
    b5ar_03_odBoxOk 7
      ⟨560, 561, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_22 :
    b5ar_03_odBoxOk 7
      ⟨561, 562, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_23 :
    b5ar_03_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_24 :
    b5ar_03_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_25 :
    b5ar_03_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_26 :
    b5ar_03_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_27 :
    b5ar_03_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_28 :
    b5ar_03_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_29 :
    b5ar_03_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_30 :
    b5ar_03_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_31 :
    b5ar_03_odBoxOk 7
      ⟨285, 286, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_32 :
    b5ar_03_odBoxOk 7
      ⟨286, 287, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_33 :
    b5ar_03_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_34 :
    b5ar_03_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_35 :
    b5ar_03_odBoxOk 7
      ⟨289, 290, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_36 :
    b5ar_03_odBoxOk 7
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_37 :
    b5ar_03_odBoxOk 7
      ⟨291, 293, 32, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_38 :
    b5ar_03_odBoxOk 7
      ⟨293, 295, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_39 :
    b5ar_03_odBoxOk 7
      ⟨295, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_40 :
    b5ar_03_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_41 :
    b5ar_03_odBoxOk 7
      ⟨299, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_42 :
    b5ar_03_odBoxOk 7
      ⟨301, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_43 :
    b5ar_03_odBoxOk 7
      ⟨303, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_44 :
    b5ar_03_odBoxOk 7
      ⟨305, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_45 :
    b5ar_03_odBoxOk 7
      ⟨307, 311, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_46 :
    b5ar_03_odBoxOk 7
      ⟨311, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_47 :
    b5ar_03_odBoxOk 7
      ⟨315, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_48 :
    b5ar_03_odBoxOk 7
      ⟨319, 323, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_49 :
    b5ar_03_odBoxOk 7
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_50 :
    b5ar_03_odBoxOk 7
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_51 :
    b5ar_03_odBoxOk 7
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_52 :
    b5ar_03_odBoxOk 7
      ⟨335, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_53 :
    b5ar_03_odBoxOk 7
      ⟨339, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_54 :
    b5ar_03_odBoxOk 7
      ⟨343, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_55 :
    b5ar_03_odBoxOk 7
      ⟨351, 359, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_56 :
    b5ar_03_odBoxOk 7
      ⟨359, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_57 :
    b5ar_03_odBoxOk 7
      ⟨367, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_58 :
    b5ar_03_odBoxOk 7
      ⟨375, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_59 :
    b5ar_03_odBoxOk 7
      ⟨383, 391, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_60 :
    b5ar_03_odBoxOk 7
      ⟨391, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_61 :
    b5ar_03_odBoxOk 7
      ⟨399, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_62 :
    b5ar_03_odBoxOk 7
      ⟨407, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_63 :
    b5ar_03_odBoxOk 7
      ⟨415, 423, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_64 :
    b5ar_03_odBoxOk 7
      ⟨423, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_65 :
    b5ar_03_odBoxOk 7
      ⟨431, 447, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_66 :
    b5ar_03_odBoxOk 7
      ⟨447, 463, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_67 :
    b5ar_03_odBoxOk 7
      ⟨463, 479, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_68 :
    b5ar_03_odBoxOk 7
      ⟨479, 495, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_69 :
    b5ar_03_odBoxOk 7
      ⟨495, 511, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_70 :
    b5ar_03_odBoxOk 7
      ⟨511, 527, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_71 :
    b5ar_03_odBoxOk 7
      ⟨527, 543, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_72 :
    b5ar_03_odBoxOk 7
      ⟨543, 559, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_73 :
    b5ar_03_odBoxOk 7
      ⟨559, 575, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_74 :
    b5ar_03_odBoxOk 7
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_75 :
    b5ar_03_odBoxOk 7
      ⟨591, 623, 32, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_76 :
    b5ar_03_odBoxOk 7
      ⟨623, 655, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_77 :
    b5ar_03_odBoxOk 7
      ⟨655, 687, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_78 :
    b5ar_03_odBoxOk 7
      ⟨687, 719, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_79 :
    b5ar_03_odBoxOk 7
      ⟨719, 751, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_80 :
    b5ar_03_odBoxOk 7
      ⟨751, 783, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_81 :
    b5ar_03_odBoxOk 7
      ⟨783, 815, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_82 :
    b5ar_03_odBoxOk 7
      ⟨815, 847, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_83 :
    b5ar_03_odBoxOk 7
      ⟨847, 911, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_84 :
    b5ar_03_odBoxOk 7
      ⟨911, 975, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_85 :
    b5ar_03_odBoxOk 7
      ⟨975, 1039, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_86 :
    b5ar_03_odBoxOk 7
      ⟨1039, 1103, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_87 :
    b5ar_03_odBoxOk 7
      ⟨1103, 1167, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_88 :
    b5ar_03_odBoxOk 7
      ⟨1167, 1231, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_89 :
    b5ar_03_odBoxOk 7
      ⟨1231, 1295, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_90 :
    b5ar_03_odBoxOk 7
      ⟨1295, 1423, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_91 :
    b5ar_03_odBoxOk 7
      ⟨1423, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 7
      48 1
      391 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 7
      48 1
      8 1 (b5ar_03_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_59 <|
  hr
private theorem b5ar_03_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 7
      48 1
      391 32 b5ar_03_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od7_91 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_03_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 7
      48 1
      8 1 b5ar_03_od7_boxes = true :=
  b5ar_03_od7_ok_s0 <|
  b5ar_03_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
