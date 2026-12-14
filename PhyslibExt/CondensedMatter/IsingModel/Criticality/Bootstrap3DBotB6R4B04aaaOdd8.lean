/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04aaaCore

/-!
# Mixed Odd Chunk 8 for `[0.5177,0.517787]x[1.3994,1.3995]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6r4b_04aaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_04aaa_od8_0 :
    b6r4b_04aaa_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_1 :
    b6r4b_04aaa_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_2 :
    b6r4b_04aaa_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_3 :
    b6r4b_04aaa_odBoxOk 8
      ⟨75, 76, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_4 :
    b6r4b_04aaa_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_5 :
    b6r4b_04aaa_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_6 :
    b6r4b_04aaa_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_7 :
    b6r4b_04aaa_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_8 :
    b6r4b_04aaa_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_9 :
    b6r4b_04aaa_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_10 :
    b6r4b_04aaa_odBoxOk 8
      ⟨158, 159, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_11 :
    b6r4b_04aaa_odBoxOk 8
      ⟨159, 160, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_12 :
    b6r4b_04aaa_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_13 :
    b6r4b_04aaa_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_14 :
    b6r4b_04aaa_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_15 :
    b6r4b_04aaa_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_16 :
    b6r4b_04aaa_odBoxOk 8
      ⟨324, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_17 :
    b6r4b_04aaa_odBoxOk 8
      ⟨325, 326, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_18 :
    b6r4b_04aaa_odBoxOk 8
      ⟨326, 327, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_19 :
    b6r4b_04aaa_odBoxOk 8
      ⟨327, 328, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_20 :
    b6r4b_04aaa_odBoxOk 8
      ⟨328, 329, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_21 :
    b6r4b_04aaa_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_22 :
    b6r4b_04aaa_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_23 :
    b6r4b_04aaa_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_24 :
    b6r4b_04aaa_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_25 :
    b6r4b_04aaa_odBoxOk 8
      ⟨333, 335, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_26 :
    b6r4b_04aaa_odBoxOk 8
      ⟨335, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_27 :
    b6r4b_04aaa_odBoxOk 8
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_28 :
    b6r4b_04aaa_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_29 :
    b6r4b_04aaa_odBoxOk 8
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_30 :
    b6r4b_04aaa_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_31 :
    b6r4b_04aaa_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_32 :
    b6r4b_04aaa_odBoxOk 8
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_33 :
    b6r4b_04aaa_odBoxOk 8
      ⟨349, 353, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_34 :
    b6r4b_04aaa_odBoxOk 8
      ⟨353, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_35 :
    b6r4b_04aaa_odBoxOk 8
      ⟨357, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_36 :
    b6r4b_04aaa_odBoxOk 8
      ⟨361, 365, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_37 :
    b6r4b_04aaa_odBoxOk 8
      ⟨365, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_38 :
    b6r4b_04aaa_odBoxOk 8
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_39 :
    b6r4b_04aaa_odBoxOk 8
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_40 :
    b6r4b_04aaa_odBoxOk 8
      ⟨377, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_41 :
    b6r4b_04aaa_odBoxOk 8
      ⟨381, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_42 :
    b6r4b_04aaa_odBoxOk 8
      ⟨385, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_43 :
    b6r4b_04aaa_odBoxOk 8
      ⟨389, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_44 :
    b6r4b_04aaa_odBoxOk 8
      ⟨393, 397, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_45 :
    b6r4b_04aaa_odBoxOk 8
      ⟨397, 401, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_46 :
    b6r4b_04aaa_odBoxOk 8
      ⟨401, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_47 :
    b6r4b_04aaa_odBoxOk 8
      ⟨405, 413, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_48 :
    b6r4b_04aaa_odBoxOk 8
      ⟨413, 421, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_49 :
    b6r4b_04aaa_odBoxOk 8
      ⟨421, 429, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_50 :
    b6r4b_04aaa_odBoxOk 8
      ⟨429, 437, 32, 35, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_51 :
    b6r4b_04aaa_odBoxOk 8
      ⟨437, 445, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_52 :
    b6r4b_04aaa_odBoxOk 8
      ⟨445, 453, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_53 :
    b6r4b_04aaa_odBoxOk 8
      ⟨453, 461, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_54 :
    b6r4b_04aaa_odBoxOk 8
      ⟨461, 469, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_55 :
    b6r4b_04aaa_odBoxOk 8
      ⟨469, 477, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_56 :
    b6r4b_04aaa_odBoxOk 8
      ⟨477, 485, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_57 :
    b6r4b_04aaa_odBoxOk 8
      ⟨485, 493, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_58 :
    b6r4b_04aaa_odBoxOk 8
      ⟨493, 509, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_59 :
    b6r4b_04aaa_odBoxOk 8
      ⟨509, 525, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_60 :
    b6r4b_04aaa_odBoxOk 8
      ⟨525, 541, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_61 :
    b6r4b_04aaa_odBoxOk 8
      ⟨541, 557, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_62 :
    b6r4b_04aaa_odBoxOk 8
      ⟨557, 573, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_63 :
    b6r4b_04aaa_odBoxOk 8
      ⟨573, 589, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_64 :
    b6r4b_04aaa_odBoxOk 8
      ⟨589, 605, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_65 :
    b6r4b_04aaa_odBoxOk 8
      ⟨605, 621, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_66 :
    b6r4b_04aaa_odBoxOk 8
      ⟨621, 637, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_67 :
    b6r4b_04aaa_odBoxOk 8
      ⟨637, 653, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_68 :
    b6r4b_04aaa_odBoxOk 8
      ⟨653, 685, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_69 :
    b6r4b_04aaa_odBoxOk 8
      ⟨685, 717, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_70 :
    b6r4b_04aaa_odBoxOk 8
      ⟨717, 749, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_71 :
    b6r4b_04aaa_odBoxOk 8
      ⟨749, 781, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_72 :
    b6r4b_04aaa_odBoxOk 8
      ⟨781, 813, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_73 :
    b6r4b_04aaa_odBoxOk 8
      ⟨813, 845, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_74 :
    b6r4b_04aaa_odBoxOk 8
      ⟨845, 877, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_75 :
    b6r4b_04aaa_odBoxOk 8
      ⟨877, 909, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_76 :
    b6r4b_04aaa_odBoxOk 8
      ⟨909, 941, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_77 :
    b6r4b_04aaa_odBoxOk 8
      ⟨941, 973, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_78 :
    b6r4b_04aaa_odBoxOk 8
      ⟨973, 1005, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_79 :
    b6r4b_04aaa_odBoxOk 8
      ⟨1005, 1069, 32, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_80 :
    b6r4b_04aaa_odBoxOk 8
      ⟨1069, 1133, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_81 :
    b6r4b_04aaa_odBoxOk 8
      ⟨1133, 1197, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_82 :
    b6r4b_04aaa_odBoxOk 8
      ⟨1197, 1261, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_83 :
    b6r4b_04aaa_odBoxOk 8
      ⟨1261, 1325, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_84 :
    b6r4b_04aaa_odBoxOk 8
      ⟨1325, 1389, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_85 :
    b6r4b_04aaa_odBoxOk 8
      ⟨1389, 1453, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_86 :
    b6r4b_04aaa_odBoxOk 8
      ⟨1453, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aaa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aaa_pPos b6r4b_04aaa_pNeg b6r4b_04aaa_pPosCol b6r4b_04aaa_pNegCol
      41416 41423 111952 111960 80000 8
      48 1
      525 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aaa_pPos b6r4b_04aaa_pNeg b6r4b_04aaa_pPosCol b6r4b_04aaa_pNegCol
      41416 41423 111952 111960 80000 8
      48 1
      9 1 (b6r4b_04aaa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_59 <|
  hr
private theorem b6r4b_04aaa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aaa_pPos b6r4b_04aaa_pNeg b6r4b_04aaa_pPosCol b6r4b_04aaa_pNegCol
      41416 41423 111952 111960 80000 8
      48 1
      525 32 b6r4b_04aaa_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aaa_od8_86 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4b_04aaa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aaa_pPos b6r4b_04aaa_pNeg b6r4b_04aaa_pPosCol b6r4b_04aaa_pNegCol
      41416 41423 111952 111960 80000 8
      48 1
      9 1 b6r4b_04aaa_od8_boxes = true :=
  b6r4b_04aaa_od8_ok_s0 <|
  b6r4b_04aaa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
