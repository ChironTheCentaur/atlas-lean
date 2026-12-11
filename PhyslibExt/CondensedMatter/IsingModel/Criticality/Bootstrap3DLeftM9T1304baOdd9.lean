/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1304baCore

/-!
# Mixed Odd Chunk 9 for `[0.5165,0.51675]x[1.408,1.4085]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `m9t13_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_04ba_od9_0 :
    m9t13_04ba_odBoxOk 9
      ⟨80, 81, 8, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_1 :
    m9t13_04ba_odBoxOk 9
      ⟨81, 82, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_2 :
    m9t13_04ba_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_3 :
    m9t13_04ba_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_4 :
    m9t13_04ba_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_5 :
    m9t13_04ba_odBoxOk 9
      ⟨167, 168, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_6 :
    m9t13_04ba_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_7 :
    m9t13_04ba_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_8 :
    m9t13_04ba_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_9 :
    m9t13_04ba_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_10 :
    m9t13_04ba_odBoxOk 9
      ⟨340, 341, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_11 :
    m9t13_04ba_odBoxOk 9
      ⟨341, 342, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_12 :
    m9t13_04ba_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_13 :
    m9t13_04ba_odBoxOk 9
      ⟨343, 344, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_14 :
    m9t13_04ba_odBoxOk 9
      ⟨344, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_15 :
    m9t13_04ba_odBoxOk 9
      ⟨345, 346, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_16 :
    m9t13_04ba_odBoxOk 9
      ⟨346, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_17 :
    m9t13_04ba_odBoxOk 9
      ⟨347, 349, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_18 :
    m9t13_04ba_odBoxOk 9
      ⟨349, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_19 :
    m9t13_04ba_odBoxOk 9
      ⟨351, 353, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_20 :
    m9t13_04ba_odBoxOk 9
      ⟨353, 355, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_21 :
    m9t13_04ba_odBoxOk 9
      ⟨355, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_22 :
    m9t13_04ba_odBoxOk 9
      ⟨357, 361, 32, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_23 :
    m9t13_04ba_odBoxOk 9
      ⟨361, 365, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_24 :
    m9t13_04ba_odBoxOk 9
      ⟨365, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_25 :
    m9t13_04ba_odBoxOk 9
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_26 :
    m9t13_04ba_odBoxOk 9
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_27 :
    m9t13_04ba_odBoxOk 9
      ⟨377, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_28 :
    m9t13_04ba_odBoxOk 9
      ⟨381, 385, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_29 :
    m9t13_04ba_odBoxOk 9
      ⟨385, 393, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_30 :
    m9t13_04ba_odBoxOk 9
      ⟨393, 401, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_31 :
    m9t13_04ba_odBoxOk 9
      ⟨401, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_32 :
    m9t13_04ba_odBoxOk 9
      ⟨409, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_33 :
    m9t13_04ba_odBoxOk 9
      ⟨417, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_34 :
    m9t13_04ba_odBoxOk 9
      ⟨425, 433, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_35 :
    m9t13_04ba_odBoxOk 9
      ⟨433, 441, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_36 :
    m9t13_04ba_odBoxOk 9
      ⟨441, 449, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_37 :
    m9t13_04ba_odBoxOk 9
      ⟨449, 465, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_38 :
    m9t13_04ba_odBoxOk 9
      ⟨465, 481, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_39 :
    m9t13_04ba_odBoxOk 9
      ⟨481, 497, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_40 :
    m9t13_04ba_odBoxOk 9
      ⟨497, 513, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_41 :
    m9t13_04ba_odBoxOk 9
      ⟨513, 529, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_42 :
    m9t13_04ba_odBoxOk 9
      ⟨529, 545, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_43 :
    m9t13_04ba_odBoxOk 9
      ⟨545, 561, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_44 :
    m9t13_04ba_odBoxOk 9
      ⟨561, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_45 :
    m9t13_04ba_odBoxOk 9
      ⟨577, 609, 32, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_46 :
    m9t13_04ba_odBoxOk 9
      ⟨609, 641, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_47 :
    m9t13_04ba_odBoxOk 9
      ⟨641, 673, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_48 :
    m9t13_04ba_odBoxOk 9
      ⟨673, 705, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_49 :
    m9t13_04ba_odBoxOk 9
      ⟨705, 737, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_50 :
    m9t13_04ba_odBoxOk 9
      ⟨737, 769, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_51 :
    m9t13_04ba_odBoxOk 9
      ⟨769, 801, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_52 :
    m9t13_04ba_odBoxOk 9
      ⟨801, 833, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_53 :
    m9t13_04ba_odBoxOk 9
      ⟨833, 897, 32, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_54 :
    m9t13_04ba_odBoxOk 9
      ⟨897, 961, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_55 :
    m9t13_04ba_odBoxOk 9
      ⟨961, 1025, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_56 :
    m9t13_04ba_odBoxOk 9
      ⟨1025, 1089, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_57 :
    m9t13_04ba_odBoxOk 9
      ⟨1089, 1153, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_58 :
    m9t13_04ba_odBoxOk 9
      ⟨1153, 1217, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_59 :
    m9t13_04ba_odBoxOk 9
      ⟨1217, 1281, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_60 :
    m9t13_04ba_odBoxOk 9
      ⟨1281, 1345, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_61 :
    m9t13_04ba_odBoxOk 9
      ⟨1345, 1409, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od9_62 :
    m9t13_04ba_odBoxOk 9
      ⟨1409, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04ba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04ba_pPos m9t13_04ba_pNeg m9t13_04ba_pPosCol m9t13_04ba_pNegCol
      2066 2067 5632 5634 4000 9
      48 1 10 1 m9t13_04ba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od9_62 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04ba_od10_0 :
    m9t13_04ba_odBoxOk 10
      ⟨88, 89, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_1 :
    m9t13_04ba_odBoxOk 10
      ⟨89, 91, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_2 :
    m9t13_04ba_odBoxOk 10
      ⟨91, 93, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_3 :
    m9t13_04ba_odBoxOk 10
      ⟨93, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_4 :
    m9t13_04ba_odBoxOk 10
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_5 :
    m9t13_04ba_odBoxOk 10
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_6 :
    m9t13_04ba_odBoxOk 10
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_7 :
    m9t13_04ba_odBoxOk 10
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_8 :
    m9t13_04ba_odBoxOk 10
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_9 :
    m9t13_04ba_odBoxOk 10
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_10 :
    m9t13_04ba_odBoxOk 10
      ⟨107, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_11 :
    m9t13_04ba_odBoxOk 10
      ⟨109, 111, 8, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_12 :
    m9t13_04ba_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_13 :
    m9t13_04ba_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_14 :
    m9t13_04ba_odBoxOk 10
      ⟨115, 119, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_15 :
    m9t13_04ba_odBoxOk 10
      ⟨119, 123, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_16 :
    m9t13_04ba_odBoxOk 10
      ⟨123, 127, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_17 :
    m9t13_04ba_odBoxOk 10
      ⟨127, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_18 :
    m9t13_04ba_odBoxOk 10
      ⟨131, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_19 :
    m9t13_04ba_odBoxOk 10
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_20 :
    m9t13_04ba_odBoxOk 10
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_21 :
    m9t13_04ba_odBoxOk 10
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_22 :
    m9t13_04ba_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_23 :
    m9t13_04ba_odBoxOk 10
      ⟨151, 159, 8, 30, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_24 :
    m9t13_04ba_odBoxOk 10
      ⟨159, 167, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_25 :
    m9t13_04ba_odBoxOk 10
      ⟨167, 175, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_26 :
    m9t13_04ba_odBoxOk 10
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_27 :
    m9t13_04ba_odBoxOk 10
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_28 :
    m9t13_04ba_odBoxOk 10
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_29 :
    m9t13_04ba_odBoxOk 10
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_30 :
    m9t13_04ba_odBoxOk 10
      ⟨207, 215, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_31 :
    m9t13_04ba_odBoxOk 10
      ⟨215, 223, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_32 :
    m9t13_04ba_odBoxOk 10
      ⟨223, 239, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_33 :
    m9t13_04ba_odBoxOk 10
      ⟨239, 255, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_34 :
    m9t13_04ba_odBoxOk 10
      ⟨255, 271, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_35 :
    m9t13_04ba_odBoxOk 10
      ⟨271, 287, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_36 :
    m9t13_04ba_odBoxOk 10
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_37 :
    m9t13_04ba_odBoxOk 10
      ⟨303, 319, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_38 :
    m9t13_04ba_odBoxOk 10
      ⟨319, 335, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_39 :
    m9t13_04ba_odBoxOk 10
      ⟨335, 351, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_40 :
    m9t13_04ba_odBoxOk 10
      ⟨351, 383, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04ba_od10_41 :
    m9t13_04ba_odBoxOk 10
      ⟨383, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04ba_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04ba_pPos m9t13_04ba_pNeg m9t13_04ba_pPosCol m9t13_04ba_pNegCol
      2066 2067 5632 5634 4000 10
      48 1 11 1 m9t13_04ba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04ba_od10_41 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
