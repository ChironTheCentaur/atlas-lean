/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q02bbaaCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.516875]x[1.3975,1.39775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t07q_02bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_02bbaa_od9_0 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_1 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨161, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_2 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨163, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_3 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨165, 166, 16, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_4 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_5 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_6 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_7 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨338, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_8 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_9 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_10 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨341, 342, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_11 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨684, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_12 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨685, 686, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_13 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨686, 687, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_14 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨687, 688, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_15 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨344, 345, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_16 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨345, 346, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_17 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨346, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_18 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨347, 349, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_19 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_20 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨351, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_21 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨353, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_22 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨357, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_23 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_24 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_25 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨369, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_26 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨373, 381, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_27 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨381, 389, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_28 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨389, 397, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_29 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨397, 405, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_30 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨405, 413, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_31 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨413, 421, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_32 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨421, 429, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_33 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨429, 437, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_34 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨437, 453, 32, 35, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_35 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨453, 469, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_36 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨469, 485, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_37 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨485, 501, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_38 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨501, 517, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_39 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨517, 533, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_40 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨533, 549, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_41 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_42 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_43 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨581, 597, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_44 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨597, 613, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_45 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨613, 629, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_46 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨629, 645, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_47 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨645, 661, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_48 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨661, 677, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_49 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨677, 709, 32, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_50 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨709, 741, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_51 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨741, 773, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_52 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨773, 805, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_53 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨805, 837, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_54 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨837, 869, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_55 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨869, 901, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_56 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨901, 933, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_57 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨933, 965, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_58 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨965, 997, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_59 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨997, 1029, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_60 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨1029, 1061, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_61 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨1061, 1093, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_62 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨1093, 1125, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_63 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨1125, 1157, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_64 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨1157, 1189, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_65 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨1189, 1253, 32, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_66 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨1253, 1317, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_67 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨1317, 1381, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_68 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨1381, 1445, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_69 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨2890, 2981, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od9_70 :
    m9t07q_02bbaa_odBoxOk 9
      ⟨2981, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07q_02bbaa_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02bbaa_pPos m9t07q_02bbaa_pNeg m9t07q_02bbaa_pPosCol m9t07q_02bbaa_pNegCol
      4134 4135 11180 11182 8000 9
      48 1 10 1 m9t07q_02bbaa_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od9_70 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
