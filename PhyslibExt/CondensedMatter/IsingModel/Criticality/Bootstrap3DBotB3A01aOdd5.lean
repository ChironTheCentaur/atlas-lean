/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A01aCore

/-!
# Mixed Odd Chunk 5 for `[0.517,0.5184]x[1.206,1.209]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b3a_01a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_01a_od5_0 :
    b3a_01a_odBoxOk 5
      ⟨48, 49, 8, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_1 :
    b3a_01a_odBoxOk 5
      ⟨98, 99, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_2 :
    b3a_01a_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_3 :
    b3a_01a_odBoxOk 5
      ⟨100, 101, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_4 :
    b3a_01a_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_5 :
    b3a_01a_odBoxOk 5
      ⟨203, 204, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_6 :
    b3a_01a_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_7 :
    b3a_01a_odBoxOk 5
      ⟨205, 206, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_8 :
    b3a_01a_odBoxOk 5
      ⟨206, 207, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_9 :
    b3a_01a_odBoxOk 5
      ⟨207, 208, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_10 :
    b3a_01a_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_11 :
    b3a_01a_odBoxOk 5
      ⟨417, 419, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_12 :
    b3a_01a_odBoxOk 5
      ⟨419, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_13 :
    b3a_01a_odBoxOk 5
      ⟨421, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_14 :
    b3a_01a_odBoxOk 5
      ⟨423, 425, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_15 :
    b3a_01a_odBoxOk 5
      ⟨425, 427, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_16 :
    b3a_01a_odBoxOk 5
      ⟨427, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_17 :
    b3a_01a_odBoxOk 5
      ⟨429, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_18 :
    b3a_01a_odBoxOk 5
      ⟨433, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_19 :
    b3a_01a_odBoxOk 5
      ⟨437, 441, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_20 :
    b3a_01a_odBoxOk 5
      ⟨441, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_21 :
    b3a_01a_odBoxOk 5
      ⟨445, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_22 :
    b3a_01a_odBoxOk 5
      ⟨449, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_23 :
    b3a_01a_odBoxOk 5
      ⟨453, 457, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_24 :
    b3a_01a_odBoxOk 5
      ⟨457, 461, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_25 :
    b3a_01a_odBoxOk 5
      ⟨461, 465, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_26 :
    b3a_01a_odBoxOk 5
      ⟨465, 469, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_27 :
    b3a_01a_odBoxOk 5
      ⟨469, 473, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_28 :
    b3a_01a_odBoxOk 5
      ⟨473, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_29 :
    b3a_01a_odBoxOk 5
      ⟨477, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_30 :
    b3a_01a_odBoxOk 5
      ⟨485, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_31 :
    b3a_01a_odBoxOk 5
      ⟨493, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_32 :
    b3a_01a_odBoxOk 5
      ⟨501, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_33 :
    b3a_01a_odBoxOk 5
      ⟨509, 517, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_34 :
    b3a_01a_odBoxOk 5
      ⟨517, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_35 :
    b3a_01a_odBoxOk 5
      ⟨525, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_36 :
    b3a_01a_odBoxOk 5
      ⟨533, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_37 :
    b3a_01a_odBoxOk 5
      ⟨541, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_38 :
    b3a_01a_odBoxOk 5
      ⟨549, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_39 :
    b3a_01a_odBoxOk 5
      ⟨557, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_40 :
    b3a_01a_odBoxOk 5
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_41 :
    b3a_01a_odBoxOk 5
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_42 :
    b3a_01a_odBoxOk 5
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_43 :
    b3a_01a_odBoxOk 5
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_44 :
    b3a_01a_odBoxOk 5
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_45 :
    b3a_01a_odBoxOk 5
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_46 :
    b3a_01a_odBoxOk 5
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_47 :
    b3a_01a_odBoxOk 5
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_48 :
    b3a_01a_odBoxOk 5
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_49 :
    b3a_01a_odBoxOk 5
      ⟨637, 645, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_50 :
    b3a_01a_odBoxOk 5
      ⟨645, 653, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_51 :
    b3a_01a_odBoxOk 5
      ⟨653, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_52 :
    b3a_01a_odBoxOk 5
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_53 :
    b3a_01a_odBoxOk 5
      ⟨669, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_54 :
    b3a_01a_odBoxOk 5
      ⟨685, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_55 :
    b3a_01a_odBoxOk 5
      ⟨701, 717, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_56 :
    b3a_01a_odBoxOk 5
      ⟨717, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_57 :
    b3a_01a_odBoxOk 5
      ⟨733, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_58 :
    b3a_01a_odBoxOk 5
      ⟨749, 765, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_59 :
    b3a_01a_odBoxOk 5
      ⟨765, 781, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_60 :
    b3a_01a_odBoxOk 5
      ⟨781, 797, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_61 :
    b3a_01a_odBoxOk 5
      ⟨797, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_62 :
    b3a_01a_odBoxOk 5
      ⟨813, 829, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_63 :
    b3a_01a_odBoxOk 5
      ⟨829, 845, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_64 :
    b3a_01a_odBoxOk 5
      ⟨845, 877, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_65 :
    b3a_01a_odBoxOk 5
      ⟨877, 909, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_66 :
    b3a_01a_odBoxOk 5
      ⟨909, 941, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_67 :
    b3a_01a_odBoxOk 5
      ⟨941, 973, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_68 :
    b3a_01a_odBoxOk 5
      ⟨973, 1005, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_69 :
    b3a_01a_odBoxOk 5
      ⟨1005, 1037, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_70 :
    b3a_01a_odBoxOk 5
      ⟨1037, 1069, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_71 :
    b3a_01a_odBoxOk 5
      ⟨1069, 1101, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_72 :
    b3a_01a_odBoxOk 5
      ⟨1101, 1133, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_73 :
    b3a_01a_odBoxOk 5
      ⟨1133, 1165, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_74 :
    b3a_01a_odBoxOk 5
      ⟨1165, 1229, 64, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_75 :
    b3a_01a_odBoxOk 5
      ⟨1229, 1293, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_76 :
    b3a_01a_odBoxOk 5
      ⟨1293, 1357, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_77 :
    b3a_01a_odBoxOk 5
      ⟨1357, 1421, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_78 :
    b3a_01a_odBoxOk 5
      ⟨1421, 1485, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_79 :
    b3a_01a_odBoxOk 5
      ⟨1485, 1549, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_80 :
    b3a_01a_odBoxOk 5
      ⟨1549, 1613, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_81 :
    b3a_01a_odBoxOk 5
      ⟨1613, 1677, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_82 :
    b3a_01a_odBoxOk 5
      ⟨1677, 1741, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_83 :
    b3a_01a_odBoxOk 5
      ⟨1741, 1805, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_84 :
    b3a_01a_odBoxOk 5
      ⟨1805, 1869, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_85 :
    b3a_01a_odBoxOk 5
      ⟨1869, 1997, 64, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_86 :
    b3a_01a_odBoxOk 5
      ⟨1997, 2125, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_87 :
    b3a_01a_odBoxOk 5
      ⟨2125, 2253, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_88 :
    b3a_01a_odBoxOk 5
      ⟨2253, 2381, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_89 :
    b3a_01a_odBoxOk 5
      ⟨2381, 2509, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_90 :
    b3a_01a_odBoxOk 5
      ⟨2509, 2637, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_91 :
    b3a_01a_odBoxOk 5
      ⟨2637, 2765, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_92 :
    b3a_01a_odBoxOk 5
      ⟨2765, 2893, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_93 :
    b3a_01a_odBoxOk 5
      ⟨2893, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_01a_pPos b3a_01a_pNeg b3a_01a_pPosCol b3a_01a_pNegCol
      2585 2592 6030 6045 5000 5
      48 1
      781 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_01a_pPos b3a_01a_pNeg b3a_01a_pPosCol b3a_01a_pNegCol
      2585 2592 6030 6045 5000 5
      48 1
      6 1 (b3a_01a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_59 <|
  hr
private theorem b3a_01a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_01a_pPos b3a_01a_pNeg b3a_01a_pPosCol b3a_01a_pNegCol
      2585 2592 6030 6045 5000 5
      48 1
      781 64 b3a_01a_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od5_93 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_01a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_01a_pPos b3a_01a_pNeg b3a_01a_pPosCol b3a_01a_pNegCol
      2585 2592 6030 6045 5000 5
      48 1
      6 1 b3a_01a_od5_boxes = true :=
  b3a_01a_od5_ok_s0 <|
  b3a_01a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
