/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q01aaCore

/-!
# Mixed Odd Chunk 9 for `[0.515,0.51525]x[1.398,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t07q_01aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_01aa_od9_0 :
    m9t07q_01aa_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_1 :
    m9t07q_01aa_odBoxOk 9
      ⟨161, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_2 :
    m9t07q_01aa_odBoxOk 9
      ⟨163, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_3 :
    m9t07q_01aa_odBoxOk 9
      ⟨165, 166, 16, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_4 :
    m9t07q_01aa_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_5 :
    m9t07q_01aa_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_6 :
    m9t07q_01aa_odBoxOk 9
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_7 :
    m9t07q_01aa_odBoxOk 9
      ⟨338, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_8 :
    m9t07q_01aa_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_9 :
    m9t07q_01aa_odBoxOk 9
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_10 :
    m9t07q_01aa_odBoxOk 9
      ⟨341, 342, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_11 :
    m9t07q_01aa_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_12 :
    m9t07q_01aa_odBoxOk 9
      ⟨343, 344, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_13 :
    m9t07q_01aa_odBoxOk 9
      ⟨344, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_14 :
    m9t07q_01aa_odBoxOk 9
      ⟨345, 346, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_15 :
    m9t07q_01aa_odBoxOk 9
      ⟨173, 174, 16, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_16 :
    m9t07q_01aa_odBoxOk 9
      ⟨174, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_17 :
    m9t07q_01aa_odBoxOk 9
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_18 :
    m9t07q_01aa_odBoxOk 9
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_19 :
    m9t07q_01aa_odBoxOk 9
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_20 :
    m9t07q_01aa_odBoxOk 9
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_21 :
    m9t07q_01aa_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_22 :
    m9t07q_01aa_odBoxOk 9
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_23 :
    m9t07q_01aa_odBoxOk 9
      ⟨185, 189, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_24 :
    m9t07q_01aa_odBoxOk 9
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_25 :
    m9t07q_01aa_odBoxOk 9
      ⟨193, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_26 :
    m9t07q_01aa_odBoxOk 9
      ⟨197, 201, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_27 :
    m9t07q_01aa_odBoxOk 9
      ⟨201, 205, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_28 :
    m9t07q_01aa_odBoxOk 9
      ⟨205, 209, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_29 :
    m9t07q_01aa_odBoxOk 9
      ⟨209, 213, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_30 :
    m9t07q_01aa_odBoxOk 9
      ⟨213, 217, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_31 :
    m9t07q_01aa_odBoxOk 9
      ⟨217, 225, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_32 :
    m9t07q_01aa_odBoxOk 9
      ⟨225, 233, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_33 :
    m9t07q_01aa_odBoxOk 9
      ⟨233, 241, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_34 :
    m9t07q_01aa_odBoxOk 9
      ⟨241, 249, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_35 :
    m9t07q_01aa_odBoxOk 9
      ⟨249, 257, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_36 :
    m9t07q_01aa_odBoxOk 9
      ⟨257, 265, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_37 :
    m9t07q_01aa_odBoxOk 9
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_38 :
    m9t07q_01aa_odBoxOk 9
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_39 :
    m9t07q_01aa_odBoxOk 9
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_40 :
    m9t07q_01aa_odBoxOk 9
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_41 :
    m9t07q_01aa_odBoxOk 9
      ⟨297, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_42 :
    m9t07q_01aa_odBoxOk 9
      ⟨305, 313, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_43 :
    m9t07q_01aa_odBoxOk 9
      ⟨313, 321, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_44 :
    m9t07q_01aa_odBoxOk 9
      ⟨321, 329, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_45 :
    m9t07q_01aa_odBoxOk 9
      ⟨329, 337, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_46 :
    m9t07q_01aa_odBoxOk 9
      ⟨337, 353, 16, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_47 :
    m9t07q_01aa_odBoxOk 9
      ⟨353, 369, 16, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_48 :
    m9t07q_01aa_odBoxOk 9
      ⟨369, 385, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_49 :
    m9t07q_01aa_odBoxOk 9
      ⟨385, 401, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_50 :
    m9t07q_01aa_odBoxOk 9
      ⟨401, 417, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_51 :
    m9t07q_01aa_odBoxOk 9
      ⟨417, 433, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_52 :
    m9t07q_01aa_odBoxOk 9
      ⟨433, 449, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_53 :
    m9t07q_01aa_odBoxOk 9
      ⟨449, 465, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_54 :
    m9t07q_01aa_odBoxOk 9
      ⟨465, 481, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_55 :
    m9t07q_01aa_odBoxOk 9
      ⟨481, 497, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_56 :
    m9t07q_01aa_odBoxOk 9
      ⟨497, 513, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_57 :
    m9t07q_01aa_odBoxOk 9
      ⟨513, 529, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_58 :
    m9t07q_01aa_odBoxOk 9
      ⟨529, 545, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_59 :
    m9t07q_01aa_odBoxOk 9
      ⟨545, 561, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_60 :
    m9t07q_01aa_odBoxOk 9
      ⟨561, 577, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_61 :
    m9t07q_01aa_odBoxOk 9
      ⟨577, 593, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_62 :
    m9t07q_01aa_odBoxOk 9
      ⟨593, 609, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_63 :
    m9t07q_01aa_odBoxOk 9
      ⟨609, 641, 16, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_64 :
    m9t07q_01aa_odBoxOk 9
      ⟨641, 673, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_65 :
    m9t07q_01aa_odBoxOk 9
      ⟨673, 705, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_66 :
    m9t07q_01aa_odBoxOk 9
      ⟨1410, 1473, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_od9_67 :
    m9t07q_01aa_odBoxOk 9
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07q_01aa_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_pPos m9t07q_01aa_pNeg m9t07q_01aa_pPosCol m9t07q_01aa_pNegCol
      2060 2061 5592 5594 4000 9
      48 1 10 1 m9t07q_01aa_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_od9_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
