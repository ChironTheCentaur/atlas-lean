/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04abCore

/-!
# Mixed Odd Chunk 8 for `[0.517787,0.517875]x[1.3994,1.3996]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6r4b_04ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_04ab_od8_0 :
    b6r4b_04ab_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_1 :
    b6r4b_04ab_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_2 :
    b6r4b_04ab_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_3 :
    b6r4b_04ab_odBoxOk 8
      ⟨75, 76, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_4 :
    b6r4b_04ab_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_5 :
    b6r4b_04ab_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_6 :
    b6r4b_04ab_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_7 :
    b6r4b_04ab_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_8 :
    b6r4b_04ab_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_9 :
    b6r4b_04ab_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_10 :
    b6r4b_04ab_odBoxOk 8
      ⟨158, 159, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_11 :
    b6r4b_04ab_odBoxOk 8
      ⟨159, 160, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_12 :
    b6r4b_04ab_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_13 :
    b6r4b_04ab_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_14 :
    b6r4b_04ab_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_15 :
    b6r4b_04ab_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_16 :
    b6r4b_04ab_odBoxOk 8
      ⟨324, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_17 :
    b6r4b_04ab_odBoxOk 8
      ⟨325, 326, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_18 :
    b6r4b_04ab_odBoxOk 8
      ⟨326, 327, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_19 :
    b6r4b_04ab_odBoxOk 8
      ⟨327, 328, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_20 :
    b6r4b_04ab_odBoxOk 8
      ⟨328, 329, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_21 :
    b6r4b_04ab_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_22 :
    b6r4b_04ab_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_23 :
    b6r4b_04ab_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_24 :
    b6r4b_04ab_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_25 :
    b6r4b_04ab_odBoxOk 8
      ⟨333, 335, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_26 :
    b6r4b_04ab_odBoxOk 8
      ⟨335, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_27 :
    b6r4b_04ab_odBoxOk 8
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_28 :
    b6r4b_04ab_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_29 :
    b6r4b_04ab_odBoxOk 8
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_30 :
    b6r4b_04ab_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_31 :
    b6r4b_04ab_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_32 :
    b6r4b_04ab_odBoxOk 8
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_33 :
    b6r4b_04ab_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_34 :
    b6r4b_04ab_odBoxOk 8
      ⟨351, 355, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_35 :
    b6r4b_04ab_odBoxOk 8
      ⟨355, 359, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_36 :
    b6r4b_04ab_odBoxOk 8
      ⟨359, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_37 :
    b6r4b_04ab_odBoxOk 8
      ⟨363, 367, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_38 :
    b6r4b_04ab_odBoxOk 8
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_39 :
    b6r4b_04ab_odBoxOk 8
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_40 :
    b6r4b_04ab_odBoxOk 8
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_41 :
    b6r4b_04ab_odBoxOk 8
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_42 :
    b6r4b_04ab_odBoxOk 8
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_43 :
    b6r4b_04ab_odBoxOk 8
      ⟨387, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_44 :
    b6r4b_04ab_odBoxOk 8
      ⟨391, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_45 :
    b6r4b_04ab_odBoxOk 8
      ⟨395, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_46 :
    b6r4b_04ab_odBoxOk 8
      ⟨399, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_47 :
    b6r4b_04ab_odBoxOk 8
      ⟨403, 411, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_48 :
    b6r4b_04ab_odBoxOk 8
      ⟨411, 419, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_49 :
    b6r4b_04ab_odBoxOk 8
      ⟨419, 427, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_50 :
    b6r4b_04ab_odBoxOk 8
      ⟨427, 435, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_51 :
    b6r4b_04ab_odBoxOk 8
      ⟨435, 443, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_52 :
    b6r4b_04ab_odBoxOk 8
      ⟨443, 451, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_53 :
    b6r4b_04ab_odBoxOk 8
      ⟨451, 459, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_54 :
    b6r4b_04ab_odBoxOk 8
      ⟨459, 467, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_55 :
    b6r4b_04ab_odBoxOk 8
      ⟨467, 475, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_56 :
    b6r4b_04ab_odBoxOk 8
      ⟨475, 483, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_57 :
    b6r4b_04ab_odBoxOk 8
      ⟨483, 491, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_58 :
    b6r4b_04ab_odBoxOk 8
      ⟨491, 507, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_59 :
    b6r4b_04ab_odBoxOk 8
      ⟨507, 523, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_60 :
    b6r4b_04ab_odBoxOk 8
      ⟨523, 539, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_61 :
    b6r4b_04ab_odBoxOk 8
      ⟨539, 555, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_62 :
    b6r4b_04ab_odBoxOk 8
      ⟨555, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_63 :
    b6r4b_04ab_odBoxOk 8
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_64 :
    b6r4b_04ab_odBoxOk 8
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_65 :
    b6r4b_04ab_odBoxOk 8
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_66 :
    b6r4b_04ab_odBoxOk 8
      ⟨619, 635, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_67 :
    b6r4b_04ab_odBoxOk 8
      ⟨635, 651, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_68 :
    b6r4b_04ab_odBoxOk 8
      ⟨651, 683, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_69 :
    b6r4b_04ab_odBoxOk 8
      ⟨683, 715, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_70 :
    b6r4b_04ab_odBoxOk 8
      ⟨715, 747, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_71 :
    b6r4b_04ab_odBoxOk 8
      ⟨747, 779, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_72 :
    b6r4b_04ab_odBoxOk 8
      ⟨779, 811, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_73 :
    b6r4b_04ab_odBoxOk 8
      ⟨811, 843, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_74 :
    b6r4b_04ab_odBoxOk 8
      ⟨843, 875, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_75 :
    b6r4b_04ab_odBoxOk 8
      ⟨875, 907, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_76 :
    b6r4b_04ab_odBoxOk 8
      ⟨907, 939, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_77 :
    b6r4b_04ab_odBoxOk 8
      ⟨939, 971, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_78 :
    b6r4b_04ab_odBoxOk 8
      ⟨971, 1003, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_79 :
    b6r4b_04ab_odBoxOk 8
      ⟨1003, 1067, 32, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_80 :
    b6r4b_04ab_odBoxOk 8
      ⟨1067, 1131, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_81 :
    b6r4b_04ab_odBoxOk 8
      ⟨1131, 1195, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_82 :
    b6r4b_04ab_odBoxOk 8
      ⟨1195, 1259, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_83 :
    b6r4b_04ab_odBoxOk 8
      ⟨1259, 1323, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_84 :
    b6r4b_04ab_odBoxOk 8
      ⟨1323, 1387, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_85 :
    b6r4b_04ab_odBoxOk 8
      ⟨1387, 1451, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_86 :
    b6r4b_04ab_odBoxOk 8
      ⟨1451, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04ab_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04ab_pPos b6r4b_04ab_pNeg b6r4b_04ab_pPosCol b6r4b_04ab_pNegCol
      41423 41430 111952 111968 80000 8
      48 1
      523 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04ab_pPos b6r4b_04ab_pNeg b6r4b_04ab_pPosCol b6r4b_04ab_pNegCol
      41423 41430 111952 111968 80000 8
      48 1
      9 1 (b6r4b_04ab_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_59 <|
  hr
private theorem b6r4b_04ab_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04ab_pPos b6r4b_04ab_pNeg b6r4b_04ab_pPosCol b6r4b_04ab_pNegCol
      41423 41430 111952 111968 80000 8
      48 1
      523 32 b6r4b_04ab_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04ab_od8_86 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4b_04ab_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04ab_pPos b6r4b_04ab_pNeg b6r4b_04ab_pPosCol b6r4b_04ab_pNegCol
      41423 41430 111952 111968 80000 8
      48 1
      9 1 b6r4b_04ab_od8_boxes = true :=
  b6r4b_04ab_od8_ok_s0 <|
  b6r4b_04ab_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
