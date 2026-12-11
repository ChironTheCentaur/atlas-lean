/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700aCore

/-!
# Mixed Odd Chunk 9 for `[0.5177,0.51805]x[1.3955,1.396]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6s2t7_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2t7_00a_od9_0 :
    b6s2t7_00a_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_1 :
    b6s2t7_00a_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_2 :
    b6s2t7_00a_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_3 :
    b6s2t7_00a_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_4 :
    b6s2t7_00a_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_5 :
    b6s2t7_00a_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_6 :
    b6s2t7_00a_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_7 :
    b6s2t7_00a_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_8 :
    b6s2t7_00a_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_9 :
    b6s2t7_00a_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_10 :
    b6s2t7_00a_odBoxOk 9
      ⟨337, 338, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_11 :
    b6s2t7_00a_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_12 :
    b6s2t7_00a_odBoxOk 9
      ⟨677, 678, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_13 :
    b6s2t7_00a_odBoxOk 9
      ⟨678, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_14 :
    b6s2t7_00a_odBoxOk 9
      ⟨679, 680, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_15 :
    b6s2t7_00a_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_16 :
    b6s2t7_00a_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_17 :
    b6s2t7_00a_odBoxOk 9
      ⟨341, 342, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_18 :
    b6s2t7_00a_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_19 :
    b6s2t7_00a_odBoxOk 9
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_20 :
    b6s2t7_00a_odBoxOk 9
      ⟨344, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_21 :
    b6s2t7_00a_odBoxOk 9
      ⟨345, 347, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_22 :
    b6s2t7_00a_odBoxOk 9
      ⟨347, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_23 :
    b6s2t7_00a_odBoxOk 9
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_24 :
    b6s2t7_00a_odBoxOk 9
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_25 :
    b6s2t7_00a_odBoxOk 9
      ⟨353, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_26 :
    b6s2t7_00a_odBoxOk 9
      ⟨357, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_27 :
    b6s2t7_00a_odBoxOk 9
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_28 :
    b6s2t7_00a_odBoxOk 9
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_29 :
    b6s2t7_00a_odBoxOk 9
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_30 :
    b6s2t7_00a_odBoxOk 9
      ⟨373, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_31 :
    b6s2t7_00a_odBoxOk 9
      ⟨377, 385, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_32 :
    b6s2t7_00a_odBoxOk 9
      ⟨385, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_33 :
    b6s2t7_00a_odBoxOk 9
      ⟨393, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_34 :
    b6s2t7_00a_odBoxOk 9
      ⟨401, 409, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_35 :
    b6s2t7_00a_odBoxOk 9
      ⟨409, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_36 :
    b6s2t7_00a_odBoxOk 9
      ⟨417, 425, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_37 :
    b6s2t7_00a_odBoxOk 9
      ⟨425, 433, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_38 :
    b6s2t7_00a_odBoxOk 9
      ⟨433, 441, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_39 :
    b6s2t7_00a_odBoxOk 9
      ⟨441, 457, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_40 :
    b6s2t7_00a_odBoxOk 9
      ⟨457, 473, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_41 :
    b6s2t7_00a_odBoxOk 9
      ⟨473, 489, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_42 :
    b6s2t7_00a_odBoxOk 9
      ⟨489, 505, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_43 :
    b6s2t7_00a_odBoxOk 9
      ⟨505, 521, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_44 :
    b6s2t7_00a_odBoxOk 9
      ⟨521, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_45 :
    b6s2t7_00a_odBoxOk 9
      ⟨537, 553, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_46 :
    b6s2t7_00a_odBoxOk 9
      ⟨553, 569, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_47 :
    b6s2t7_00a_odBoxOk 9
      ⟨569, 585, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_48 :
    b6s2t7_00a_odBoxOk 9
      ⟨585, 601, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_49 :
    b6s2t7_00a_odBoxOk 9
      ⟨601, 617, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_50 :
    b6s2t7_00a_odBoxOk 9
      ⟨617, 633, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_51 :
    b6s2t7_00a_odBoxOk 9
      ⟨633, 649, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_52 :
    b6s2t7_00a_odBoxOk 9
      ⟨649, 681, 32, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_53 :
    b6s2t7_00a_odBoxOk 9
      ⟨681, 713, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_54 :
    b6s2t7_00a_odBoxOk 9
      ⟨713, 745, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_55 :
    b6s2t7_00a_odBoxOk 9
      ⟨745, 777, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_56 :
    b6s2t7_00a_odBoxOk 9
      ⟨777, 809, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_57 :
    b6s2t7_00a_odBoxOk 9
      ⟨809, 841, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_58 :
    b6s2t7_00a_odBoxOk 9
      ⟨841, 873, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_59 :
    b6s2t7_00a_odBoxOk 9
      ⟨873, 905, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_60 :
    b6s2t7_00a_odBoxOk 9
      ⟨905, 937, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_61 :
    b6s2t7_00a_odBoxOk 9
      ⟨937, 969, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_62 :
    b6s2t7_00a_odBoxOk 9
      ⟨969, 1001, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_63 :
    b6s2t7_00a_odBoxOk 9
      ⟨1001, 1033, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_64 :
    b6s2t7_00a_odBoxOk 9
      ⟨1033, 1065, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_65 :
    b6s2t7_00a_odBoxOk 9
      ⟨1065, 1097, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_66 :
    b6s2t7_00a_odBoxOk 9
      ⟨1097, 1161, 32, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_67 :
    b6s2t7_00a_odBoxOk 9
      ⟨1161, 1225, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_68 :
    b6s2t7_00a_odBoxOk 9
      ⟨1225, 1289, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_69 :
    b6s2t7_00a_odBoxOk 9
      ⟨1289, 1353, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_70 :
    b6s2t7_00a_odBoxOk 9
      ⟨1353, 1417, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_71 :
    b6s2t7_00a_odBoxOk 9
      ⟨2834, 2953, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00a_od9_72 :
    b6s2t7_00a_odBoxOk 9
      ⟨2953, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00a_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00a_pPos b6s2t7_00a_pNeg b6s2t7_00a_pPosCol b6s2t7_00a_pNegCol
      10354 10361 27910 27920 20000 9
      48 1 10 1 b6s2t7_00a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00a_od9_72 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
