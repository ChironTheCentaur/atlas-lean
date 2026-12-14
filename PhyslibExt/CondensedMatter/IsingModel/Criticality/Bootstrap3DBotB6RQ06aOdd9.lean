/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ06aCore

/-!
# Mixed Odd Chunk 9 for `[0.51735,0.517525]x[1.396,1.3962]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6rq_06a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_06a_od9_0 :
    b6rq_06a_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_1 :
    b6rq_06a_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_2 :
    b6rq_06a_odBoxOk 9
      ⟨81, 82, 8, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_3 :
    b6rq_06a_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_4 :
    b6rq_06a_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_5 :
    b6rq_06a_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_6 :
    b6rq_06a_odBoxOk 9
      ⟨167, 168, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_7 :
    b6rq_06a_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_8 :
    b6rq_06a_odBoxOk 9
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_9 :
    b6rq_06a_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_10 :
    b6rq_06a_odBoxOk 9
      ⟨339, 340, 32, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_11 :
    b6rq_06a_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_12 :
    b6rq_06a_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_13 :
    b6rq_06a_odBoxOk 9
      ⟨682, 683, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_14 :
    b6rq_06a_odBoxOk 9
      ⟨683, 684, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_15 :
    b6rq_06a_odBoxOk 9
      ⟨342, 343, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_16 :
    b6rq_06a_odBoxOk 9
      ⟨343, 344, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_17 :
    b6rq_06a_odBoxOk 9
      ⟨344, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_18 :
    b6rq_06a_odBoxOk 9
      ⟨345, 347, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_19 :
    b6rq_06a_odBoxOk 9
      ⟨347, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_20 :
    b6rq_06a_odBoxOk 9
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_21 :
    b6rq_06a_odBoxOk 9
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_22 :
    b6rq_06a_odBoxOk 9
      ⟨353, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_23 :
    b6rq_06a_odBoxOk 9
      ⟨357, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_24 :
    b6rq_06a_odBoxOk 9
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_25 :
    b6rq_06a_odBoxOk 9
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_26 :
    b6rq_06a_odBoxOk 9
      ⟨369, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_27 :
    b6rq_06a_odBoxOk 9
      ⟨373, 381, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_28 :
    b6rq_06a_odBoxOk 9
      ⟨381, 389, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_29 :
    b6rq_06a_odBoxOk 9
      ⟨389, 397, 32, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_30 :
    b6rq_06a_odBoxOk 9
      ⟨397, 405, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_31 :
    b6rq_06a_odBoxOk 9
      ⟨405, 413, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_32 :
    b6rq_06a_odBoxOk 9
      ⟨413, 421, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_33 :
    b6rq_06a_odBoxOk 9
      ⟨421, 429, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_34 :
    b6rq_06a_odBoxOk 9
      ⟨429, 437, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_35 :
    b6rq_06a_odBoxOk 9
      ⟨437, 453, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_36 :
    b6rq_06a_odBoxOk 9
      ⟨453, 469, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_37 :
    b6rq_06a_odBoxOk 9
      ⟨469, 485, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_38 :
    b6rq_06a_odBoxOk 9
      ⟨485, 501, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_39 :
    b6rq_06a_odBoxOk 9
      ⟨501, 517, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_40 :
    b6rq_06a_odBoxOk 9
      ⟨517, 533, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_41 :
    b6rq_06a_odBoxOk 9
      ⟨533, 549, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_42 :
    b6rq_06a_odBoxOk 9
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_43 :
    b6rq_06a_odBoxOk 9
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_44 :
    b6rq_06a_odBoxOk 9
      ⟨581, 597, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_45 :
    b6rq_06a_odBoxOk 9
      ⟨597, 613, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_46 :
    b6rq_06a_odBoxOk 9
      ⟨613, 629, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_47 :
    b6rq_06a_odBoxOk 9
      ⟨629, 645, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_48 :
    b6rq_06a_odBoxOk 9
      ⟨645, 677, 32, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_49 :
    b6rq_06a_odBoxOk 9
      ⟨677, 709, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_50 :
    b6rq_06a_odBoxOk 9
      ⟨709, 741, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_51 :
    b6rq_06a_odBoxOk 9
      ⟨741, 773, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_52 :
    b6rq_06a_odBoxOk 9
      ⟨773, 805, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_53 :
    b6rq_06a_odBoxOk 9
      ⟨805, 837, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_54 :
    b6rq_06a_odBoxOk 9
      ⟨837, 869, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_55 :
    b6rq_06a_odBoxOk 9
      ⟨869, 901, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_56 :
    b6rq_06a_odBoxOk 9
      ⟨901, 933, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_57 :
    b6rq_06a_odBoxOk 9
      ⟨933, 965, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_58 :
    b6rq_06a_odBoxOk 9
      ⟨965, 997, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_59 :
    b6rq_06a_odBoxOk 9
      ⟨997, 1029, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_60 :
    b6rq_06a_odBoxOk 9
      ⟨1029, 1061, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_61 :
    b6rq_06a_odBoxOk 9
      ⟨1061, 1093, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_62 :
    b6rq_06a_odBoxOk 9
      ⟨1093, 1125, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_63 :
    b6rq_06a_odBoxOk 9
      ⟨1125, 1157, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_64 :
    b6rq_06a_odBoxOk 9
      ⟨1157, 1221, 32, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_65 :
    b6rq_06a_odBoxOk 9
      ⟨1221, 1285, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_66 :
    b6rq_06a_odBoxOk 9
      ⟨1285, 1349, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_67 :
    b6rq_06a_odBoxOk 9
      ⟨1349, 1413, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_68 :
    b6rq_06a_odBoxOk 9
      ⟨2826, 2949, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od9_69 :
    b6rq_06a_odBoxOk 9
      ⟨2949, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rq_06a_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 9
      48 1 10 1 b6rq_06a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od9_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
