/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbaCore

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.5184]x[1.382792,1.383146]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b5art5_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bba_od7_0 :
    b5art5_00bba_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_1 :
    b5art5_00bba_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_2 :
    b5art5_00bba_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_3 :
    b5art5_00bba_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_4 :
    b5art5_00bba_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_5 :
    b5art5_00bba_odBoxOk 7
      ⟨133, 134, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_6 :
    b5art5_00bba_odBoxOk 7
      ⟨134, 135, 16, 40, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_7 :
    b5art5_00bba_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_8 :
    b5art5_00bba_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_9 :
    b5art5_00bba_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_10 :
    b5art5_00bba_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_11 :
    b5art5_00bba_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_12 :
    b5art5_00bba_odBoxOk 7
      ⟨275, 276, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_13 :
    b5art5_00bba_odBoxOk 7
      ⟨276, 277, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_14 :
    b5art5_00bba_odBoxOk 7
      ⟨554, 555, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_15 :
    b5art5_00bba_odBoxOk 7
      ⟨555, 556, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_16 :
    b5art5_00bba_odBoxOk 7
      ⟨556, 557, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_17 :
    b5art5_00bba_odBoxOk 7
      ⟨557, 558, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_18 :
    b5art5_00bba_odBoxOk 7
      ⟨558, 559, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_19 :
    b5art5_00bba_odBoxOk 7
      ⟨559, 560, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_20 :
    b5art5_00bba_odBoxOk 7
      ⟨560, 561, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_21 :
    b5art5_00bba_odBoxOk 7
      ⟨561, 562, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_22 :
    b5art5_00bba_odBoxOk 7
      ⟨562, 563, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_23 :
    b5art5_00bba_odBoxOk 7
      ⟨563, 564, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_24 :
    b5art5_00bba_odBoxOk 7
      ⟨564, 565, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_25 :
    b5art5_00bba_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_26 :
    b5art5_00bba_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_27 :
    b5art5_00bba_odBoxOk 7
      ⟨567, 568, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_28 :
    b5art5_00bba_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_29 :
    b5art5_00bba_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_30 :
    b5art5_00bba_odBoxOk 7
      ⟨570, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_31 :
    b5art5_00bba_odBoxOk 7
      ⟨571, 573, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_32 :
    b5art5_00bba_odBoxOk 7
      ⟨573, 575, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_33 :
    b5art5_00bba_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_34 :
    b5art5_00bba_odBoxOk 7
      ⟨577, 579, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_35 :
    b5art5_00bba_odBoxOk 7
      ⟨579, 581, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_36 :
    b5art5_00bba_odBoxOk 7
      ⟨581, 583, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_37 :
    b5art5_00bba_odBoxOk 7
      ⟨583, 587, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_38 :
    b5art5_00bba_odBoxOk 7
      ⟨587, 591, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_39 :
    b5art5_00bba_odBoxOk 7
      ⟨591, 595, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_40 :
    b5art5_00bba_odBoxOk 7
      ⟨595, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_41 :
    b5art5_00bba_odBoxOk 7
      ⟨599, 603, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_42 :
    b5art5_00bba_odBoxOk 7
      ⟨603, 607, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_43 :
    b5art5_00bba_odBoxOk 7
      ⟨607, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_44 :
    b5art5_00bba_odBoxOk 7
      ⟨611, 619, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_45 :
    b5art5_00bba_odBoxOk 7
      ⟨619, 627, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_46 :
    b5art5_00bba_odBoxOk 7
      ⟨627, 635, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_47 :
    b5art5_00bba_odBoxOk 7
      ⟨635, 643, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_48 :
    b5art5_00bba_odBoxOk 7
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_49 :
    b5art5_00bba_odBoxOk 7
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_50 :
    b5art5_00bba_odBoxOk 7
      ⟨659, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_51 :
    b5art5_00bba_odBoxOk 7
      ⟨667, 675, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_52 :
    b5art5_00bba_odBoxOk 7
      ⟨675, 683, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_53 :
    b5art5_00bba_odBoxOk 7
      ⟨683, 699, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_54 :
    b5art5_00bba_odBoxOk 7
      ⟨699, 715, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_55 :
    b5art5_00bba_odBoxOk 7
      ⟨715, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_56 :
    b5art5_00bba_odBoxOk 7
      ⟨731, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_57 :
    b5art5_00bba_odBoxOk 7
      ⟨747, 763, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_58 :
    b5art5_00bba_odBoxOk 7
      ⟨763, 779, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_59 :
    b5art5_00bba_odBoxOk 7
      ⟨779, 795, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_60 :
    b5art5_00bba_odBoxOk 7
      ⟨795, 811, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_61 :
    b5art5_00bba_odBoxOk 7
      ⟨811, 827, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_62 :
    b5art5_00bba_odBoxOk 7
      ⟨827, 843, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_63 :
    b5art5_00bba_odBoxOk 7
      ⟨843, 859, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_64 :
    b5art5_00bba_odBoxOk 7
      ⟨859, 891, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_65 :
    b5art5_00bba_odBoxOk 7
      ⟨891, 923, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_66 :
    b5art5_00bba_odBoxOk 7
      ⟨923, 955, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_67 :
    b5art5_00bba_odBoxOk 7
      ⟨955, 987, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_68 :
    b5art5_00bba_odBoxOk 7
      ⟨987, 1019, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_69 :
    b5art5_00bba_odBoxOk 7
      ⟨1019, 1051, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_70 :
    b5art5_00bba_odBoxOk 7
      ⟨1051, 1083, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_71 :
    b5art5_00bba_odBoxOk 7
      ⟨1083, 1115, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_72 :
    b5art5_00bba_odBoxOk 7
      ⟨1115, 1147, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_73 :
    b5art5_00bba_odBoxOk 7
      ⟨1147, 1179, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_74 :
    b5art5_00bba_odBoxOk 7
      ⟨1179, 1243, 64, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_75 :
    b5art5_00bba_odBoxOk 7
      ⟨1243, 1307, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_76 :
    b5art5_00bba_odBoxOk 7
      ⟨1307, 1371, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_77 :
    b5art5_00bba_odBoxOk 7
      ⟨1371, 1435, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_78 :
    b5art5_00bba_odBoxOk 7
      ⟨1435, 1499, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_79 :
    b5art5_00bba_odBoxOk 7
      ⟨1499, 1563, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_80 :
    b5art5_00bba_odBoxOk 7
      ⟨1563, 1627, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_81 :
    b5art5_00bba_odBoxOk 7
      ⟨1627, 1691, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_82 :
    b5art5_00bba_odBoxOk 7
      ⟨1691, 1819, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_83 :
    b5art5_00bba_odBoxOk 7
      ⟨1819, 1947, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_84 :
    b5art5_00bba_odBoxOk 7
      ⟨1947, 2075, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_85 :
    b5art5_00bba_odBoxOk 7
      ⟨2075, 2203, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_86 :
    b5art5_00bba_odBoxOk 7
      ⟨2203, 2331, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_87 :
    b5art5_00bba_odBoxOk 7
      ⟨2331, 2459, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_88 :
    b5art5_00bba_odBoxOk 7
      ⟨2459, 2587, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_89 :
    b5art5_00bba_odBoxOk 7
      ⟨2587, 2843, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_90 :
    b5art5_00bba_odBoxOk 7
      ⟨2843, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 7
      48 1
      795 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 7
      48 1
      8 1 (b5art5_00bba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_59 <|
  hr
private theorem b5art5_00bba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 7
      48 1
      795 64 b5art5_00bba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od7_90 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5art5_00bba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 7
      48 1
      8 1 b5art5_00bba_od7_boxes = true :=
  b5art5_00bba_od7_ok_s0 <|
  b5art5_00bba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
