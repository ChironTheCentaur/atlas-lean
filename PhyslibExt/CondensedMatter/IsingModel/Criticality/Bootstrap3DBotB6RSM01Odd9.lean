/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM01Core

/-!
# Mixed Odd Chunk 9 for `[0.5175,0.517625]x[1.3995,1.3997]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6rsm_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_01_od9_0 :
    b6rsm_01_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_1 :
    b6rsm_01_odBoxOk 9
      ⟨161, 163, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_2 :
    b6rsm_01_odBoxOk 9
      ⟨163, 165, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_3 :
    b6rsm_01_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_4 :
    b6rsm_01_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_5 :
    b6rsm_01_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_6 :
    b6rsm_01_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_7 :
    b6rsm_01_odBoxOk 9
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_8 :
    b6rsm_01_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_9 :
    b6rsm_01_odBoxOk 9
      ⟨339, 340, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_10 :
    b6rsm_01_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_11 :
    b6rsm_01_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_12 :
    b6rsm_01_odBoxOk 9
      ⟨341, 342, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_13 :
    b6rsm_01_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_14 :
    b6rsm_01_odBoxOk 9
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_15 :
    b6rsm_01_odBoxOk 9
      ⟨172, 173, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_16 :
    b6rsm_01_odBoxOk 9
      ⟨173, 174, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_17 :
    b6rsm_01_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_18 :
    b6rsm_01_odBoxOk 9
      ⟨175, 177, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_19 :
    b6rsm_01_odBoxOk 9
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_20 :
    b6rsm_01_odBoxOk 9
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_21 :
    b6rsm_01_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_22 :
    b6rsm_01_odBoxOk 9
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_23 :
    b6rsm_01_odBoxOk 9
      ⟨185, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_24 :
    b6rsm_01_odBoxOk 9
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_25 :
    b6rsm_01_odBoxOk 9
      ⟨193, 197, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_26 :
    b6rsm_01_odBoxOk 9
      ⟨197, 201, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_27 :
    b6rsm_01_odBoxOk 9
      ⟨201, 205, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_28 :
    b6rsm_01_odBoxOk 9
      ⟨205, 209, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_29 :
    b6rsm_01_odBoxOk 9
      ⟨209, 217, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_30 :
    b6rsm_01_odBoxOk 9
      ⟨217, 225, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_31 :
    b6rsm_01_odBoxOk 9
      ⟨225, 233, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_32 :
    b6rsm_01_odBoxOk 9
      ⟨233, 241, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_33 :
    b6rsm_01_odBoxOk 9
      ⟨241, 249, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_34 :
    b6rsm_01_odBoxOk 9
      ⟨249, 257, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_35 :
    b6rsm_01_odBoxOk 9
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_36 :
    b6rsm_01_odBoxOk 9
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_37 :
    b6rsm_01_odBoxOk 9
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_38 :
    b6rsm_01_odBoxOk 9
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_39 :
    b6rsm_01_odBoxOk 9
      ⟨289, 305, 16, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_40 :
    b6rsm_01_odBoxOk 9
      ⟨305, 321, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_41 :
    b6rsm_01_odBoxOk 9
      ⟨321, 337, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_42 :
    b6rsm_01_odBoxOk 9
      ⟨337, 353, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_43 :
    b6rsm_01_odBoxOk 9
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_44 :
    b6rsm_01_odBoxOk 9
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_45 :
    b6rsm_01_odBoxOk 9
      ⟨385, 401, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_46 :
    b6rsm_01_odBoxOk 9
      ⟨401, 417, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_47 :
    b6rsm_01_odBoxOk 9
      ⟨417, 433, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_48 :
    b6rsm_01_odBoxOk 9
      ⟨433, 449, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_49 :
    b6rsm_01_odBoxOk 9
      ⟨449, 465, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_50 :
    b6rsm_01_odBoxOk 9
      ⟨465, 481, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_51 :
    b6rsm_01_odBoxOk 9
      ⟨481, 513, 16, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_52 :
    b6rsm_01_odBoxOk 9
      ⟨513, 545, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_53 :
    b6rsm_01_odBoxOk 9
      ⟨545, 577, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_54 :
    b6rsm_01_odBoxOk 9
      ⟨577, 609, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_55 :
    b6rsm_01_odBoxOk 9
      ⟨609, 641, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_56 :
    b6rsm_01_odBoxOk 9
      ⟨641, 673, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_57 :
    b6rsm_01_odBoxOk 9
      ⟨673, 705, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_58 :
    b6rsm_01_odBoxOk 9
      ⟨1410, 1473, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_01_od9_59 :
    b6rsm_01_odBoxOk 9
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_01_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_01_pPos b6rsm_01_pNeg b6rsm_01_pPosCol b6rsm_01_pNegCol
      20700 20705 55980 55988 40000 9
      48 1 10 1 b6rsm_01_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_01_od9_59 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
