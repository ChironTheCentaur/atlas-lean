/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbbCore

/-!
# Mixed Odd Chunk 8 for `[0.51805,0.5184]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b3b_09bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbbbb_od8_0 :
    b3b_09bbbbb_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_1 :
    b3b_09bbbbb_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_2 :
    b3b_09bbbbb_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_3 :
    b3b_09bbbbb_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_4 :
    b3b_09bbbbb_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_5 :
    b3b_09bbbbb_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_6 :
    b3b_09bbbbb_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_7 :
    b3b_09bbbbb_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_8 :
    b3b_09bbbbb_odBoxOk 8
      ⟨155, 156, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_9 :
    b3b_09bbbbb_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_10 :
    b3b_09bbbbb_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_11 :
    b3b_09bbbbb_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_12 :
    b3b_09bbbbb_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_13 :
    b3b_09bbbbb_odBoxOk 8
      ⟨316, 317, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_14 :
    b3b_09bbbbb_odBoxOk 8
      ⟨317, 318, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_15 :
    b3b_09bbbbb_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_16 :
    b3b_09bbbbb_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_17 :
    b3b_09bbbbb_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_18 :
    b3b_09bbbbb_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_19 :
    b3b_09bbbbb_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_20 :
    b3b_09bbbbb_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_21 :
    b3b_09bbbbb_odBoxOk 8
      ⟨324, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_22 :
    b3b_09bbbbb_odBoxOk 8
      ⟨325, 326, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_23 :
    b3b_09bbbbb_odBoxOk 8
      ⟨326, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_24 :
    b3b_09bbbbb_odBoxOk 8
      ⟨327, 329, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_25 :
    b3b_09bbbbb_odBoxOk 8
      ⟨329, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_26 :
    b3b_09bbbbb_odBoxOk 8
      ⟨331, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_27 :
    b3b_09bbbbb_odBoxOk 8
      ⟨333, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_28 :
    b3b_09bbbbb_odBoxOk 8
      ⟨335, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_29 :
    b3b_09bbbbb_odBoxOk 8
      ⟨337, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_30 :
    b3b_09bbbbb_odBoxOk 8
      ⟨339, 341, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_31 :
    b3b_09bbbbb_odBoxOk 8
      ⟨341, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_32 :
    b3b_09bbbbb_odBoxOk 8
      ⟨345, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_33 :
    b3b_09bbbbb_odBoxOk 8
      ⟨349, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_34 :
    b3b_09bbbbb_odBoxOk 8
      ⟨353, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_35 :
    b3b_09bbbbb_odBoxOk 8
      ⟨357, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_36 :
    b3b_09bbbbb_odBoxOk 8
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_37 :
    b3b_09bbbbb_odBoxOk 8
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_38 :
    b3b_09bbbbb_odBoxOk 8
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_39 :
    b3b_09bbbbb_odBoxOk 8
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_40 :
    b3b_09bbbbb_odBoxOk 8
      ⟨377, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_41 :
    b3b_09bbbbb_odBoxOk 8
      ⟨381, 389, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_42 :
    b3b_09bbbbb_odBoxOk 8
      ⟨389, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_43 :
    b3b_09bbbbb_odBoxOk 8
      ⟨397, 405, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_44 :
    b3b_09bbbbb_odBoxOk 8
      ⟨405, 413, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_45 :
    b3b_09bbbbb_odBoxOk 8
      ⟨413, 421, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_46 :
    b3b_09bbbbb_odBoxOk 8
      ⟨421, 429, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_47 :
    b3b_09bbbbb_odBoxOk 8
      ⟨429, 437, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_48 :
    b3b_09bbbbb_odBoxOk 8
      ⟨437, 445, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_49 :
    b3b_09bbbbb_odBoxOk 8
      ⟨445, 453, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_50 :
    b3b_09bbbbb_odBoxOk 8
      ⟨453, 469, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_51 :
    b3b_09bbbbb_odBoxOk 8
      ⟨469, 485, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_52 :
    b3b_09bbbbb_odBoxOk 8
      ⟨485, 501, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_53 :
    b3b_09bbbbb_odBoxOk 8
      ⟨501, 517, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_54 :
    b3b_09bbbbb_odBoxOk 8
      ⟨517, 533, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_55 :
    b3b_09bbbbb_odBoxOk 8
      ⟨533, 549, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_56 :
    b3b_09bbbbb_odBoxOk 8
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_57 :
    b3b_09bbbbb_odBoxOk 8
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_58 :
    b3b_09bbbbb_odBoxOk 8
      ⟨581, 613, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_59 :
    b3b_09bbbbb_odBoxOk 8
      ⟨613, 645, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_60 :
    b3b_09bbbbb_odBoxOk 8
      ⟨645, 677, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_61 :
    b3b_09bbbbb_odBoxOk 8
      ⟨677, 709, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_62 :
    b3b_09bbbbb_odBoxOk 8
      ⟨709, 741, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_63 :
    b3b_09bbbbb_odBoxOk 8
      ⟨741, 773, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_64 :
    b3b_09bbbbb_odBoxOk 8
      ⟨773, 805, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_65 :
    b3b_09bbbbb_odBoxOk 8
      ⟨805, 869, 32, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_66 :
    b3b_09bbbbb_odBoxOk 8
      ⟨869, 933, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_67 :
    b3b_09bbbbb_odBoxOk 8
      ⟨933, 997, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_68 :
    b3b_09bbbbb_odBoxOk 8
      ⟨997, 1061, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_69 :
    b3b_09bbbbb_odBoxOk 8
      ⟨1061, 1125, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_70 :
    b3b_09bbbbb_odBoxOk 8
      ⟨1125, 1189, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_71 :
    b3b_09bbbbb_odBoxOk 8
      ⟨1189, 1253, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_72 :
    b3b_09bbbbb_odBoxOk 8
      ⟨1253, 1317, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_73 :
    b3b_09bbbbb_odBoxOk 8
      ⟨1317, 1445, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od8_74 :
    b3b_09bbbbb_odBoxOk 8
      ⟨1445, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbbbb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 8
      48 1 9 1 b3b_09bbbbb_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od8_74 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
