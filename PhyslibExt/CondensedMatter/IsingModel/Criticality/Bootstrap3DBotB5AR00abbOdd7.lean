/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00abbCore

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.5184]x[1.375354,1.375708]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b5ar_00abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_00abb_od7_0 :
    b5ar_00abb_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_1 :
    b5ar_00abb_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_2 :
    b5ar_00abb_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_3 :
    b5ar_00abb_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_4 :
    b5ar_00abb_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_5 :
    b5ar_00abb_odBoxOk 7
      ⟨133, 134, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_6 :
    b5ar_00abb_odBoxOk 7
      ⟨268, 269, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_7 :
    b5ar_00abb_odBoxOk 7
      ⟨269, 270, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_8 :
    b5ar_00abb_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_9 :
    b5ar_00abb_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_10 :
    b5ar_00abb_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_11 :
    b5ar_00abb_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_12 :
    b5ar_00abb_odBoxOk 7
      ⟨274, 275, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_13 :
    b5ar_00abb_odBoxOk 7
      ⟨275, 276, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_14 :
    b5ar_00abb_odBoxOk 7
      ⟨276, 277, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_15 :
    b5ar_00abb_odBoxOk 7
      ⟨554, 555, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_16 :
    b5ar_00abb_odBoxOk 7
      ⟨555, 556, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_17 :
    b5ar_00abb_odBoxOk 7
      ⟨556, 557, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_18 :
    b5ar_00abb_odBoxOk 7
      ⟨557, 558, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_19 :
    b5ar_00abb_odBoxOk 7
      ⟨558, 559, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_20 :
    b5ar_00abb_odBoxOk 7
      ⟨559, 560, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_21 :
    b5ar_00abb_odBoxOk 7
      ⟨560, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_22 :
    b5ar_00abb_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_23 :
    b5ar_00abb_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_24 :
    b5ar_00abb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_25 :
    b5ar_00abb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_26 :
    b5ar_00abb_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_27 :
    b5ar_00abb_odBoxOk 7
      ⟨566, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_28 :
    b5ar_00abb_odBoxOk 7
      ⟨567, 568, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_29 :
    b5ar_00abb_odBoxOk 7
      ⟨284, 285, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_30 :
    b5ar_00abb_odBoxOk 7
      ⟨285, 286, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_31 :
    b5ar_00abb_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_32 :
    b5ar_00abb_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_33 :
    b5ar_00abb_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_34 :
    b5ar_00abb_odBoxOk 7
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_35 :
    b5ar_00abb_odBoxOk 7
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_36 :
    b5ar_00abb_odBoxOk 7
      ⟨291, 293, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_37 :
    b5ar_00abb_odBoxOk 7
      ⟨293, 295, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_38 :
    b5ar_00abb_odBoxOk 7
      ⟨295, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_39 :
    b5ar_00abb_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_40 :
    b5ar_00abb_odBoxOk 7
      ⟨299, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_41 :
    b5ar_00abb_odBoxOk 7
      ⟨301, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_42 :
    b5ar_00abb_odBoxOk 7
      ⟨303, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_43 :
    b5ar_00abb_odBoxOk 7
      ⟨305, 309, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_44 :
    b5ar_00abb_odBoxOk 7
      ⟨309, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_45 :
    b5ar_00abb_odBoxOk 7
      ⟨313, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_46 :
    b5ar_00abb_odBoxOk 7
      ⟨317, 321, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_47 :
    b5ar_00abb_odBoxOk 7
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_48 :
    b5ar_00abb_odBoxOk 7
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_49 :
    b5ar_00abb_odBoxOk 7
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_50 :
    b5ar_00abb_odBoxOk 7
      ⟨333, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_51 :
    b5ar_00abb_odBoxOk 7
      ⟨337, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_52 :
    b5ar_00abb_odBoxOk 7
      ⟨341, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_53 :
    b5ar_00abb_odBoxOk 7
      ⟨349, 357, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_54 :
    b5ar_00abb_odBoxOk 7
      ⟨357, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_55 :
    b5ar_00abb_odBoxOk 7
      ⟨365, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_56 :
    b5ar_00abb_odBoxOk 7
      ⟨373, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_57 :
    b5ar_00abb_odBoxOk 7
      ⟨381, 389, 32, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_58 :
    b5ar_00abb_odBoxOk 7
      ⟨389, 397, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_59 :
    b5ar_00abb_odBoxOk 7
      ⟨397, 405, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_60 :
    b5ar_00abb_odBoxOk 7
      ⟨405, 413, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_61 :
    b5ar_00abb_odBoxOk 7
      ⟨413, 421, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_62 :
    b5ar_00abb_odBoxOk 7
      ⟨421, 429, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_63 :
    b5ar_00abb_odBoxOk 7
      ⟨429, 445, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_64 :
    b5ar_00abb_odBoxOk 7
      ⟨445, 461, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_65 :
    b5ar_00abb_odBoxOk 7
      ⟨461, 477, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_66 :
    b5ar_00abb_odBoxOk 7
      ⟨477, 493, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_67 :
    b5ar_00abb_odBoxOk 7
      ⟨493, 509, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_68 :
    b5ar_00abb_odBoxOk 7
      ⟨509, 525, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_69 :
    b5ar_00abb_odBoxOk 7
      ⟨525, 541, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_70 :
    b5ar_00abb_odBoxOk 7
      ⟨541, 557, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_71 :
    b5ar_00abb_odBoxOk 7
      ⟨557, 573, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_72 :
    b5ar_00abb_odBoxOk 7
      ⟨573, 589, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_73 :
    b5ar_00abb_odBoxOk 7
      ⟨589, 621, 32, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_74 :
    b5ar_00abb_odBoxOk 7
      ⟨621, 653, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_75 :
    b5ar_00abb_odBoxOk 7
      ⟨653, 685, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_76 :
    b5ar_00abb_odBoxOk 7
      ⟨685, 717, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_77 :
    b5ar_00abb_odBoxOk 7
      ⟨717, 749, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_78 :
    b5ar_00abb_odBoxOk 7
      ⟨749, 781, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_79 :
    b5ar_00abb_odBoxOk 7
      ⟨781, 813, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_80 :
    b5ar_00abb_odBoxOk 7
      ⟨813, 845, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_81 :
    b5ar_00abb_odBoxOk 7
      ⟨845, 909, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_82 :
    b5ar_00abb_odBoxOk 7
      ⟨909, 973, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_83 :
    b5ar_00abb_odBoxOk 7
      ⟨973, 1037, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_84 :
    b5ar_00abb_odBoxOk 7
      ⟨1037, 1101, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_85 :
    b5ar_00abb_odBoxOk 7
      ⟨1101, 1165, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_86 :
    b5ar_00abb_odBoxOk 7
      ⟨1165, 1229, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_87 :
    b5ar_00abb_odBoxOk 7
      ⟨1229, 1293, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_88 :
    b5ar_00abb_odBoxOk 7
      ⟨1293, 1421, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_89 :
    b5ar_00abb_odBoxOk 7
      ⟨1421, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 7
      48 1
      405 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 7
      48 1
      8 1 (b5ar_00abb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_59 <|
  hr
private theorem b5ar_00abb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 7
      48 1
      405 32 b5ar_00abb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od7_89 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_00abb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 7
      48 1
      8 1 b5ar_00abb_od7_boxes = true :=
  b5ar_00abb_od7_ok_s0 <|
  b5ar_00abb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
