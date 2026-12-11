/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbaCore

/-!
# Mixed Odd Chunk 9 for `[0.518225,0.5184]x[1.396,1.39625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6q1_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bba_od9_0 :
    b6q1_03bba_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_1 :
    b6q1_03bba_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_2 :
    b6q1_03bba_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_3 :
    b6q1_03bba_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_4 :
    b6q1_03bba_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_5 :
    b6q1_03bba_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_6 :
    b6q1_03bba_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_7 :
    b6q1_03bba_odBoxOk 9
      ⟨334, 335, 32, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_8 :
    b6q1_03bba_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_9 :
    b6q1_03bba_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_10 :
    b6q1_03bba_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_11 :
    b6q1_03bba_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_12 :
    b6q1_03bba_odBoxOk 9
      ⟨677, 678, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_13 :
    b6q1_03bba_odBoxOk 9
      ⟨678, 679, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_14 :
    b6q1_03bba_odBoxOk 9
      ⟨679, 680, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_15 :
    b6q1_03bba_odBoxOk 9
      ⟨680, 681, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_16 :
    b6q1_03bba_odBoxOk 9
      ⟨681, 682, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_17 :
    b6q1_03bba_odBoxOk 9
      ⟨682, 683, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_18 :
    b6q1_03bba_odBoxOk 9
      ⟨683, 684, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_19 :
    b6q1_03bba_odBoxOk 9
      ⟨342, 343, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_20 :
    b6q1_03bba_odBoxOk 9
      ⟨343, 344, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_21 :
    b6q1_03bba_odBoxOk 9
      ⟨344, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_22 :
    b6q1_03bba_odBoxOk 9
      ⟨345, 347, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_23 :
    b6q1_03bba_odBoxOk 9
      ⟨347, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_24 :
    b6q1_03bba_odBoxOk 9
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_25 :
    b6q1_03bba_odBoxOk 9
      ⟨351, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_26 :
    b6q1_03bba_odBoxOk 9
      ⟨353, 357, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_27 :
    b6q1_03bba_odBoxOk 9
      ⟨357, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_28 :
    b6q1_03bba_odBoxOk 9
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_29 :
    b6q1_03bba_odBoxOk 9
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_30 :
    b6q1_03bba_odBoxOk 9
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_31 :
    b6q1_03bba_odBoxOk 9
      ⟨373, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_32 :
    b6q1_03bba_odBoxOk 9
      ⟨377, 385, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_33 :
    b6q1_03bba_odBoxOk 9
      ⟨385, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_34 :
    b6q1_03bba_odBoxOk 9
      ⟨393, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_35 :
    b6q1_03bba_odBoxOk 9
      ⟨401, 409, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_36 :
    b6q1_03bba_odBoxOk 9
      ⟨409, 417, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_37 :
    b6q1_03bba_odBoxOk 9
      ⟨417, 425, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_38 :
    b6q1_03bba_odBoxOk 9
      ⟨425, 433, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_39 :
    b6q1_03bba_odBoxOk 9
      ⟨433, 441, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_40 :
    b6q1_03bba_odBoxOk 9
      ⟨441, 449, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_41 :
    b6q1_03bba_odBoxOk 9
      ⟨449, 465, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_42 :
    b6q1_03bba_odBoxOk 9
      ⟨465, 481, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_43 :
    b6q1_03bba_odBoxOk 9
      ⟨481, 497, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_44 :
    b6q1_03bba_odBoxOk 9
      ⟨497, 513, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_45 :
    b6q1_03bba_odBoxOk 9
      ⟨513, 529, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_46 :
    b6q1_03bba_odBoxOk 9
      ⟨529, 545, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_47 :
    b6q1_03bba_odBoxOk 9
      ⟨545, 561, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_48 :
    b6q1_03bba_odBoxOk 9
      ⟨561, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_49 :
    b6q1_03bba_odBoxOk 9
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_50 :
    b6q1_03bba_odBoxOk 9
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_51 :
    b6q1_03bba_odBoxOk 9
      ⟨609, 625, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_52 :
    b6q1_03bba_odBoxOk 9
      ⟨625, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_53 :
    b6q1_03bba_odBoxOk 9
      ⟨641, 657, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_54 :
    b6q1_03bba_odBoxOk 9
      ⟨657, 673, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_55 :
    b6q1_03bba_odBoxOk 9
      ⟨673, 689, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_56 :
    b6q1_03bba_odBoxOk 9
      ⟨689, 705, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_57 :
    b6q1_03bba_odBoxOk 9
      ⟨705, 721, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_58 :
    b6q1_03bba_odBoxOk 9
      ⟨721, 753, 32, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_59 :
    b6q1_03bba_odBoxOk 9
      ⟨753, 785, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_60 :
    b6q1_03bba_odBoxOk 9
      ⟨785, 817, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_61 :
    b6q1_03bba_odBoxOk 9
      ⟨817, 849, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_62 :
    b6q1_03bba_odBoxOk 9
      ⟨849, 881, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_63 :
    b6q1_03bba_odBoxOk 9
      ⟨881, 913, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_64 :
    b6q1_03bba_odBoxOk 9
      ⟨913, 945, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_65 :
    b6q1_03bba_odBoxOk 9
      ⟨945, 977, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_66 :
    b6q1_03bba_odBoxOk 9
      ⟨977, 1009, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_67 :
    b6q1_03bba_odBoxOk 9
      ⟨1009, 1041, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_68 :
    b6q1_03bba_odBoxOk 9
      ⟨1041, 1073, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_69 :
    b6q1_03bba_odBoxOk 9
      ⟨1073, 1105, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_70 :
    b6q1_03bba_odBoxOk 9
      ⟨1105, 1137, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_71 :
    b6q1_03bba_odBoxOk 9
      ⟨1137, 1169, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_72 :
    b6q1_03bba_odBoxOk 9
      ⟨1169, 1201, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_73 :
    b6q1_03bba_odBoxOk 9
      ⟨1201, 1233, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_74 :
    b6q1_03bba_odBoxOk 9
      ⟨1233, 1265, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_75 :
    b6q1_03bba_odBoxOk 9
      ⟨1265, 1329, 32, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_76 :
    b6q1_03bba_odBoxOk 9
      ⟨1329, 1393, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_77 :
    b6q1_03bba_odBoxOk 9
      ⟨1393, 1457, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_78 :
    b6q1_03bba_odBoxOk 9
      ⟨2914, 2993, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od9_79 :
    b6q1_03bba_odBoxOk 9
      ⟨2993, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6q1_03bba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 9
      48 1 10 1 b6q1_03bba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od9_79 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
