/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B03aabbCore

/-!
# Mixed Odd Chunk 9 for `[0.517744,0.517787]x[1.398875,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `b6r3b_03aabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3b_03aabb_od9_0 :
    b6r3b_03aabb_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_1 :
    b6r3b_03aabb_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_2 :
    b6r3b_03aabb_odBoxOk 9
      ⟨81, 82, 8, 38, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_3 :
    b6r3b_03aabb_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_4 :
    b6r3b_03aabb_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_5 :
    b6r3b_03aabb_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_6 :
    b6r3b_03aabb_odBoxOk 9
      ⟨334, 335, 32, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_7 :
    b6r3b_03aabb_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_8 :
    b6r3b_03aabb_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_9 :
    b6r3b_03aabb_odBoxOk 9
      ⟨337, 338, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_10 :
    b6r3b_03aabb_odBoxOk 9
      ⟨338, 339, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_11 :
    b6r3b_03aabb_odBoxOk 9
      ⟨339, 340, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_12 :
    b6r3b_03aabb_odBoxOk 9
      ⟨340, 341, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_13 :
    b6r3b_03aabb_odBoxOk 9
      ⟨341, 342, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_14 :
    b6r3b_03aabb_odBoxOk 9
      ⟨342, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_15 :
    b6r3b_03aabb_odBoxOk 9
      ⟨343, 345, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_16 :
    b6r3b_03aabb_odBoxOk 9
      ⟨345, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_17 :
    b6r3b_03aabb_odBoxOk 9
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_18 :
    b6r3b_03aabb_odBoxOk 9
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_19 :
    b6r3b_03aabb_odBoxOk 9
      ⟨351, 355, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_20 :
    b6r3b_03aabb_odBoxOk 9
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_21 :
    b6r3b_03aabb_odBoxOk 9
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_22 :
    b6r3b_03aabb_odBoxOk 9
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_23 :
    b6r3b_03aabb_odBoxOk 9
      ⟨367, 371, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_24 :
    b6r3b_03aabb_odBoxOk 9
      ⟨371, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_25 :
    b6r3b_03aabb_odBoxOk 9
      ⟨379, 387, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_26 :
    b6r3b_03aabb_odBoxOk 9
      ⟨387, 395, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_27 :
    b6r3b_03aabb_odBoxOk 9
      ⟨395, 403, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_28 :
    b6r3b_03aabb_odBoxOk 9
      ⟨403, 411, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_29 :
    b6r3b_03aabb_odBoxOk 9
      ⟨411, 419, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_30 :
    b6r3b_03aabb_odBoxOk 9
      ⟨419, 427, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_31 :
    b6r3b_03aabb_odBoxOk 9
      ⟨427, 435, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_32 :
    b6r3b_03aabb_odBoxOk 9
      ⟨435, 451, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_33 :
    b6r3b_03aabb_odBoxOk 9
      ⟨451, 467, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_34 :
    b6r3b_03aabb_odBoxOk 9
      ⟨467, 483, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_35 :
    b6r3b_03aabb_odBoxOk 9
      ⟨483, 499, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_36 :
    b6r3b_03aabb_odBoxOk 9
      ⟨499, 515, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_37 :
    b6r3b_03aabb_odBoxOk 9
      ⟨515, 531, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_38 :
    b6r3b_03aabb_odBoxOk 9
      ⟨531, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_39 :
    b6r3b_03aabb_odBoxOk 9
      ⟨547, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_40 :
    b6r3b_03aabb_odBoxOk 9
      ⟨563, 579, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_41 :
    b6r3b_03aabb_odBoxOk 9
      ⟨579, 595, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_42 :
    b6r3b_03aabb_odBoxOk 9
      ⟨595, 611, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_43 :
    b6r3b_03aabb_odBoxOk 9
      ⟨611, 627, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_44 :
    b6r3b_03aabb_odBoxOk 9
      ⟨627, 643, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_45 :
    b6r3b_03aabb_odBoxOk 9
      ⟨643, 675, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_46 :
    b6r3b_03aabb_odBoxOk 9
      ⟨675, 707, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_47 :
    b6r3b_03aabb_odBoxOk 9
      ⟨707, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_48 :
    b6r3b_03aabb_odBoxOk 9
      ⟨739, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_49 :
    b6r3b_03aabb_odBoxOk 9
      ⟨771, 803, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_50 :
    b6r3b_03aabb_odBoxOk 9
      ⟨803, 835, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_51 :
    b6r3b_03aabb_odBoxOk 9
      ⟨835, 867, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_52 :
    b6r3b_03aabb_odBoxOk 9
      ⟨867, 899, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_53 :
    b6r3b_03aabb_odBoxOk 9
      ⟨899, 931, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_54 :
    b6r3b_03aabb_odBoxOk 9
      ⟨931, 963, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_55 :
    b6r3b_03aabb_odBoxOk 9
      ⟨963, 995, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_56 :
    b6r3b_03aabb_odBoxOk 9
      ⟨995, 1027, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_57 :
    b6r3b_03aabb_odBoxOk 9
      ⟨1027, 1059, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_58 :
    b6r3b_03aabb_odBoxOk 9
      ⟨1059, 1123, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_59 :
    b6r3b_03aabb_odBoxOk 9
      ⟨1123, 1187, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_60 :
    b6r3b_03aabb_odBoxOk 9
      ⟨1187, 1251, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_61 :
    b6r3b_03aabb_odBoxOk 9
      ⟨1251, 1315, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_62 :
    b6r3b_03aabb_odBoxOk 9
      ⟨1315, 1379, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_63 :
    b6r3b_03aabb_odBoxOk 9
      ⟨1379, 1443, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od9_64 :
    b6r3b_03aabb_odBoxOk 9
      ⟨1443, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r3b_03aabb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03aabb_pPos b6r3b_03aabb_pNeg b6r3b_03aabb_pPosCol b6r3b_03aabb_pNegCol
      82839 82846 223820 223840 160000 9
      48 1 10 1 b6r3b_03aabb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od9_64 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3b_03aabb_od10_0 :
    b6r3b_03aabb_odBoxOk 10
      ⟨44, 45, 4, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_1 :
    b6r3b_03aabb_odBoxOk 10
      ⟨45, 46, 4, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_2 :
    b6r3b_03aabb_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_3 :
    b6r3b_03aabb_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_4 :
    b6r3b_03aabb_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_5 :
    b6r3b_03aabb_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_6 :
    b6r3b_03aabb_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_7 :
    b6r3b_03aabb_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_8 :
    b6r3b_03aabb_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_9 :
    b6r3b_03aabb_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_10 :
    b6r3b_03aabb_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_11 :
    b6r3b_03aabb_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_12 :
    b6r3b_03aabb_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_13 :
    b6r3b_03aabb_odBoxOk 10
      ⟨103, 105, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_14 :
    b6r3b_03aabb_odBoxOk 10
      ⟨105, 107, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_15 :
    b6r3b_03aabb_odBoxOk 10
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_16 :
    b6r3b_03aabb_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_17 :
    b6r3b_03aabb_odBoxOk 10
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_18 :
    b6r3b_03aabb_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_19 :
    b6r3b_03aabb_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_20 :
    b6r3b_03aabb_odBoxOk 10
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_21 :
    b6r3b_03aabb_odBoxOk 10
      ⟨119, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_22 :
    b6r3b_03aabb_odBoxOk 10
      ⟨121, 125, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_23 :
    b6r3b_03aabb_odBoxOk 10
      ⟨125, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_24 :
    b6r3b_03aabb_odBoxOk 10
      ⟨129, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_25 :
    b6r3b_03aabb_odBoxOk 10
      ⟨133, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_26 :
    b6r3b_03aabb_odBoxOk 10
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_27 :
    b6r3b_03aabb_odBoxOk 10
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_28 :
    b6r3b_03aabb_odBoxOk 10
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_29 :
    b6r3b_03aabb_odBoxOk 10
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_30 :
    b6r3b_03aabb_odBoxOk 10
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_31 :
    b6r3b_03aabb_odBoxOk 10
      ⟨157, 165, 8, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_32 :
    b6r3b_03aabb_odBoxOk 10
      ⟨165, 173, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_33 :
    b6r3b_03aabb_odBoxOk 10
      ⟨173, 181, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_34 :
    b6r3b_03aabb_odBoxOk 10
      ⟨181, 189, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_35 :
    b6r3b_03aabb_odBoxOk 10
      ⟨189, 197, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_36 :
    b6r3b_03aabb_odBoxOk 10
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_37 :
    b6r3b_03aabb_odBoxOk 10
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_38 :
    b6r3b_03aabb_odBoxOk 10
      ⟨213, 221, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_39 :
    b6r3b_03aabb_odBoxOk 10
      ⟨221, 229, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_40 :
    b6r3b_03aabb_odBoxOk 10
      ⟨229, 237, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_41 :
    b6r3b_03aabb_odBoxOk 10
      ⟨237, 253, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_42 :
    b6r3b_03aabb_odBoxOk 10
      ⟨253, 269, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_43 :
    b6r3b_03aabb_odBoxOk 10
      ⟨269, 285, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_44 :
    b6r3b_03aabb_odBoxOk 10
      ⟨285, 301, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_45 :
    b6r3b_03aabb_odBoxOk 10
      ⟨301, 317, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_46 :
    b6r3b_03aabb_odBoxOk 10
      ⟨317, 333, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_47 :
    b6r3b_03aabb_odBoxOk 10
      ⟨333, 349, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_48 :
    b6r3b_03aabb_odBoxOk 10
      ⟨349, 365, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od10_49 :
    b6r3b_03aabb_odBoxOk 10
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r3b_03aabb_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03aabb_pPos b6r3b_03aabb_pNeg b6r3b_03aabb_pPosCol b6r3b_03aabb_pNegCol
      82839 82846 223820 223840 160000 10
      48 1 11 1 b6r3b_03aabb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od10_49 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
