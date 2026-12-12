/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1304bbabbCore

/-!
# Mixed Odd Chunk 9 for `[0.516875,0.517]x[1.408125,1.40825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..11]` for `m9t13_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_04bbabb_od9_0 :
    m9t13_04bbabb_odBoxOk 9
      ⟨80, 81, 8, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_1 :
    m9t13_04bbabb_odBoxOk 9
      ⟨81, 82, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_2 :
    m9t13_04bbabb_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_3 :
    m9t13_04bbabb_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_4 :
    m9t13_04bbabb_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_5 :
    m9t13_04bbabb_odBoxOk 9
      ⟨167, 168, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_6 :
    m9t13_04bbabb_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_7 :
    m9t13_04bbabb_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_8 :
    m9t13_04bbabb_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_9 :
    m9t13_04bbabb_odBoxOk 9
      ⟨339, 340, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_10 :
    m9t13_04bbabb_odBoxOk 9
      ⟨340, 341, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_11 :
    m9t13_04bbabb_odBoxOk 9
      ⟨341, 342, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_12 :
    m9t13_04bbabb_odBoxOk 9
      ⟨342, 343, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_13 :
    m9t13_04bbabb_odBoxOk 9
      ⟨343, 344, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_14 :
    m9t13_04bbabb_odBoxOk 9
      ⟨344, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_15 :
    m9t13_04bbabb_odBoxOk 9
      ⟨345, 346, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_16 :
    m9t13_04bbabb_odBoxOk 9
      ⟨346, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_17 :
    m9t13_04bbabb_odBoxOk 9
      ⟨347, 349, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_18 :
    m9t13_04bbabb_odBoxOk 9
      ⟨349, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_19 :
    m9t13_04bbabb_odBoxOk 9
      ⟨351, 353, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_20 :
    m9t13_04bbabb_odBoxOk 9
      ⟨353, 355, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_21 :
    m9t13_04bbabb_odBoxOk 9
      ⟨355, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_22 :
    m9t13_04bbabb_odBoxOk 9
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_23 :
    m9t13_04bbabb_odBoxOk 9
      ⟨359, 363, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_24 :
    m9t13_04bbabb_odBoxOk 9
      ⟨363, 367, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_25 :
    m9t13_04bbabb_odBoxOk 9
      ⟨367, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_26 :
    m9t13_04bbabb_odBoxOk 9
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_27 :
    m9t13_04bbabb_odBoxOk 9
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_28 :
    m9t13_04bbabb_odBoxOk 9
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_29 :
    m9t13_04bbabb_odBoxOk 9
      ⟨383, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_30 :
    m9t13_04bbabb_odBoxOk 9
      ⟨387, 395, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_31 :
    m9t13_04bbabb_odBoxOk 9
      ⟨395, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_32 :
    m9t13_04bbabb_odBoxOk 9
      ⟨403, 411, 32, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_33 :
    m9t13_04bbabb_odBoxOk 9
      ⟨411, 419, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_34 :
    m9t13_04bbabb_odBoxOk 9
      ⟨419, 427, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_35 :
    m9t13_04bbabb_odBoxOk 9
      ⟨427, 435, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_36 :
    m9t13_04bbabb_odBoxOk 9
      ⟨435, 443, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_37 :
    m9t13_04bbabb_odBoxOk 9
      ⟨443, 451, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_38 :
    m9t13_04bbabb_odBoxOk 9
      ⟨451, 467, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_39 :
    m9t13_04bbabb_odBoxOk 9
      ⟨467, 483, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_40 :
    m9t13_04bbabb_odBoxOk 9
      ⟨483, 499, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_41 :
    m9t13_04bbabb_odBoxOk 9
      ⟨499, 515, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_42 :
    m9t13_04bbabb_odBoxOk 9
      ⟨515, 531, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_43 :
    m9t13_04bbabb_odBoxOk 9
      ⟨531, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_44 :
    m9t13_04bbabb_odBoxOk 9
      ⟨547, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_45 :
    m9t13_04bbabb_odBoxOk 9
      ⟨563, 579, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_46 :
    m9t13_04bbabb_odBoxOk 9
      ⟨579, 611, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_47 :
    m9t13_04bbabb_odBoxOk 9
      ⟨611, 643, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_48 :
    m9t13_04bbabb_odBoxOk 9
      ⟨643, 675, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_49 :
    m9t13_04bbabb_odBoxOk 9
      ⟨675, 707, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_50 :
    m9t13_04bbabb_odBoxOk 9
      ⟨707, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_51 :
    m9t13_04bbabb_odBoxOk 9
      ⟨739, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_52 :
    m9t13_04bbabb_odBoxOk 9
      ⟨771, 803, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_53 :
    m9t13_04bbabb_odBoxOk 9
      ⟨803, 835, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_54 :
    m9t13_04bbabb_odBoxOk 9
      ⟨835, 899, 32, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_55 :
    m9t13_04bbabb_odBoxOk 9
      ⟨899, 963, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_56 :
    m9t13_04bbabb_odBoxOk 9
      ⟨963, 1027, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_57 :
    m9t13_04bbabb_odBoxOk 9
      ⟨1027, 1091, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_58 :
    m9t13_04bbabb_odBoxOk 9
      ⟨1091, 1155, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_59 :
    m9t13_04bbabb_odBoxOk 9
      ⟨1155, 1219, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_60 :
    m9t13_04bbabb_odBoxOk 9
      ⟨1219, 1283, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_61 :
    m9t13_04bbabb_odBoxOk 9
      ⟨1283, 1347, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_62 :
    m9t13_04bbabb_odBoxOk 9
      ⟨1347, 1411, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od9_63 :
    m9t13_04bbabb_odBoxOk 9
      ⟨1411, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 9
      48 1 10 1 m9t13_04bbabb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od9_63 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od10_0 :
    m9t13_04bbabb_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_1 :
    m9t13_04bbabb_odBoxOk 10
      ⟨89, 91, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_2 :
    m9t13_04bbabb_odBoxOk 10
      ⟨91, 93, 8, 37, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_3 :
    m9t13_04bbabb_odBoxOk 10
      ⟨93, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_4 :
    m9t13_04bbabb_odBoxOk 10
      ⟨95, 97, 8, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_5 :
    m9t13_04bbabb_odBoxOk 10
      ⟨97, 99, 8, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_6 :
    m9t13_04bbabb_odBoxOk 10
      ⟨99, 101, 8, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_7 :
    m9t13_04bbabb_odBoxOk 10
      ⟨101, 103, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_8 :
    m9t13_04bbabb_odBoxOk 10
      ⟨103, 105, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_9 :
    m9t13_04bbabb_odBoxOk 10
      ⟨105, 107, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_10 :
    m9t13_04bbabb_odBoxOk 10
      ⟨107, 109, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_11 :
    m9t13_04bbabb_odBoxOk 10
      ⟨109, 111, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_12 :
    m9t13_04bbabb_odBoxOk 10
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_13 :
    m9t13_04bbabb_odBoxOk 10
      ⟨113, 115, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_14 :
    m9t13_04bbabb_odBoxOk 10
      ⟨115, 119, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_15 :
    m9t13_04bbabb_odBoxOk 10
      ⟨119, 123, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_16 :
    m9t13_04bbabb_odBoxOk 10
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_17 :
    m9t13_04bbabb_odBoxOk 10
      ⟨127, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_18 :
    m9t13_04bbabb_odBoxOk 10
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_19 :
    m9t13_04bbabb_odBoxOk 10
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_20 :
    m9t13_04bbabb_odBoxOk 10
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_21 :
    m9t13_04bbabb_odBoxOk 10
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_22 :
    m9t13_04bbabb_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_23 :
    m9t13_04bbabb_odBoxOk 10
      ⟨151, 159, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_24 :
    m9t13_04bbabb_odBoxOk 10
      ⟨159, 167, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_25 :
    m9t13_04bbabb_odBoxOk 10
      ⟨167, 175, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_26 :
    m9t13_04bbabb_odBoxOk 10
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_27 :
    m9t13_04bbabb_odBoxOk 10
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_28 :
    m9t13_04bbabb_odBoxOk 10
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_29 :
    m9t13_04bbabb_odBoxOk 10
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_30 :
    m9t13_04bbabb_odBoxOk 10
      ⟨207, 215, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_31 :
    m9t13_04bbabb_odBoxOk 10
      ⟨215, 223, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_32 :
    m9t13_04bbabb_odBoxOk 10
      ⟨223, 239, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_33 :
    m9t13_04bbabb_odBoxOk 10
      ⟨239, 255, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_34 :
    m9t13_04bbabb_odBoxOk 10
      ⟨255, 271, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_35 :
    m9t13_04bbabb_odBoxOk 10
      ⟨271, 287, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_36 :
    m9t13_04bbabb_odBoxOk 10
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_37 :
    m9t13_04bbabb_odBoxOk 10
      ⟨303, 319, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_38 :
    m9t13_04bbabb_odBoxOk 10
      ⟨319, 335, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_39 :
    m9t13_04bbabb_odBoxOk 10
      ⟨335, 351, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_40 :
    m9t13_04bbabb_odBoxOk 10
      ⟨351, 383, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od10_41 :
    m9t13_04bbabb_odBoxOk 10
      ⟨383, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 10
      48 1 11 1 m9t13_04bbabb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od10_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od11_0 :
    m9t13_04bbabb_odBoxOk 11
      ⟨48, 49, 4, 36, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_1 :
    m9t13_04bbabb_odBoxOk 11
      ⟨49, 50, 4, 36, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_2 :
    m9t13_04bbabb_odBoxOk 11
      ⟨50, 51, 4, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_3 :
    m9t13_04bbabb_odBoxOk 11
      ⟨51, 52, 4, 36, 13, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_4 :
    m9t13_04bbabb_odBoxOk 11
      ⟨52, 53, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_5 :
    m9t13_04bbabb_odBoxOk 11
      ⟨53, 54, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_6 :
    m9t13_04bbabb_odBoxOk 11
      ⟨54, 55, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_7 :
    m9t13_04bbabb_odBoxOk 11
      ⟨55, 56, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_8 :
    m9t13_04bbabb_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_9 :
    m9t13_04bbabb_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_10 :
    m9t13_04bbabb_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_11 :
    m9t13_04bbabb_odBoxOk 11
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_12 :
    m9t13_04bbabb_odBoxOk 11
      ⟨30, 31, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_13 :
    m9t13_04bbabb_odBoxOk 11
      ⟨31, 32, 2, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_14 :
    m9t13_04bbabb_odBoxOk 11
      ⟨32, 33, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_15 :
    m9t13_04bbabb_odBoxOk 11
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_16 :
    m9t13_04bbabb_odBoxOk 11
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_17 :
    m9t13_04bbabb_odBoxOk 11
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_18 :
    m9t13_04bbabb_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_19 :
    m9t13_04bbabb_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_20 :
    m9t13_04bbabb_odBoxOk 11
      ⟨19, 20, 1, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_21 :
    m9t13_04bbabb_odBoxOk 11
      ⟨20, 21, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_22 :
    m9t13_04bbabb_odBoxOk 11
      ⟨21, 22, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_23 :
    m9t13_04bbabb_odBoxOk 11
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_24 :
    m9t13_04bbabb_odBoxOk 11
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_25 :
    m9t13_04bbabb_odBoxOk 11
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_26 :
    m9t13_04bbabb_odBoxOk 11
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_27 :
    m9t13_04bbabb_odBoxOk 11
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_28 :
    m9t13_04bbabb_odBoxOk 11
      ⟨27, 29, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_29 :
    m9t13_04bbabb_odBoxOk 11
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_30 :
    m9t13_04bbabb_odBoxOk 11
      ⟨31, 33, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_31 :
    m9t13_04bbabb_odBoxOk 11
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_32 :
    m9t13_04bbabb_odBoxOk 11
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_33 :
    m9t13_04bbabb_odBoxOk 11
      ⟨37, 39, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_34 :
    m9t13_04bbabb_odBoxOk 11
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_35 :
    m9t13_04bbabb_odBoxOk 11
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_36 :
    m9t13_04bbabb_odBoxOk 11
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od11_37 :
    m9t13_04bbabb_odBoxOk 11
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 11
      48 1 12 1 m9t13_04bbabb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od11_37 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
