/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbaaCore

/-!
# Mixed Odd Chunk 7 for `[0.517,0.5177]x[1.2585,1.25925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b3a_09bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbaa_od7_0 :
    b3a_09bbaa_odBoxOk 7
      ⟨64, 65, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_1 :
    b3a_09bbaa_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_2 :
    b3a_09bbaa_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_3 :
    b3a_09bbaa_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_4 :
    b3a_09bbaa_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_5 :
    b3a_09bbaa_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_6 :
    b3a_09bbaa_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_7 :
    b3a_09bbaa_odBoxOk 7
      ⟨136, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_8 :
    b3a_09bbaa_odBoxOk 7
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_9 :
    b3a_09bbaa_odBoxOk 7
      ⟨138, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_10 :
    b3a_09bbaa_odBoxOk 7
      ⟨139, 140, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_11 :
    b3a_09bbaa_odBoxOk 7
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_12 :
    b3a_09bbaa_odBoxOk 7
      ⟨141, 143, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_13 :
    b3a_09bbaa_odBoxOk 7
      ⟨143, 145, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_14 :
    b3a_09bbaa_odBoxOk 7
      ⟨145, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_15 :
    b3a_09bbaa_odBoxOk 7
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_16 :
    b3a_09bbaa_odBoxOk 7
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_17 :
    b3a_09bbaa_odBoxOk 7
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_18 :
    b3a_09bbaa_odBoxOk 7
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_19 :
    b3a_09bbaa_odBoxOk 7
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_20 :
    b3a_09bbaa_odBoxOk 7
      ⟨157, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_21 :
    b3a_09bbaa_odBoxOk 7
      ⟨159, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_22 :
    b3a_09bbaa_odBoxOk 7
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_23 :
    b3a_09bbaa_odBoxOk 7
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_24 :
    b3a_09bbaa_odBoxOk 7
      ⟨165, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_25 :
    b3a_09bbaa_odBoxOk 7
      ⟨169, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_26 :
    b3a_09bbaa_odBoxOk 7
      ⟨173, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_27 :
    b3a_09bbaa_odBoxOk 7
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_28 :
    b3a_09bbaa_odBoxOk 7
      ⟨181, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_29 :
    b3a_09bbaa_odBoxOk 7
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_30 :
    b3a_09bbaa_odBoxOk 7
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_31 :
    b3a_09bbaa_odBoxOk 7
      ⟨193, 197, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_32 :
    b3a_09bbaa_odBoxOk 7
      ⟨197, 201, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_33 :
    b3a_09bbaa_odBoxOk 7
      ⟨201, 205, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_34 :
    b3a_09bbaa_odBoxOk 7
      ⟨205, 209, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_35 :
    b3a_09bbaa_odBoxOk 7
      ⟨209, 213, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_36 :
    b3a_09bbaa_odBoxOk 7
      ⟨213, 217, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_37 :
    b3a_09bbaa_odBoxOk 7
      ⟨217, 225, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_38 :
    b3a_09bbaa_odBoxOk 7
      ⟨225, 233, 16, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_39 :
    b3a_09bbaa_odBoxOk 7
      ⟨233, 241, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_40 :
    b3a_09bbaa_odBoxOk 7
      ⟨241, 249, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_41 :
    b3a_09bbaa_odBoxOk 7
      ⟨249, 257, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_42 :
    b3a_09bbaa_odBoxOk 7
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_43 :
    b3a_09bbaa_odBoxOk 7
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_44 :
    b3a_09bbaa_odBoxOk 7
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_45 :
    b3a_09bbaa_odBoxOk 7
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_46 :
    b3a_09bbaa_odBoxOk 7
      ⟨289, 297, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_47 :
    b3a_09bbaa_odBoxOk 7
      ⟨297, 305, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_48 :
    b3a_09bbaa_odBoxOk 7
      ⟨305, 321, 16, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_49 :
    b3a_09bbaa_odBoxOk 7
      ⟨321, 337, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_50 :
    b3a_09bbaa_odBoxOk 7
      ⟨337, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_51 :
    b3a_09bbaa_odBoxOk 7
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_52 :
    b3a_09bbaa_odBoxOk 7
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_53 :
    b3a_09bbaa_odBoxOk 7
      ⟨385, 401, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_54 :
    b3a_09bbaa_odBoxOk 7
      ⟨401, 417, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_55 :
    b3a_09bbaa_odBoxOk 7
      ⟨417, 433, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_56 :
    b3a_09bbaa_odBoxOk 7
      ⟨433, 449, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_57 :
    b3a_09bbaa_odBoxOk 7
      ⟨449, 465, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_58 :
    b3a_09bbaa_odBoxOk 7
      ⟨465, 481, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_59 :
    b3a_09bbaa_odBoxOk 7
      ⟨481, 513, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_60 :
    b3a_09bbaa_odBoxOk 7
      ⟨513, 545, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_61 :
    b3a_09bbaa_odBoxOk 7
      ⟨545, 577, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_62 :
    b3a_09bbaa_odBoxOk 7
      ⟨577, 609, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_63 :
    b3a_09bbaa_odBoxOk 7
      ⟨609, 641, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_64 :
    b3a_09bbaa_odBoxOk 7
      ⟨641, 673, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_65 :
    b3a_09bbaa_odBoxOk 7
      ⟨673, 705, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_66 :
    b3a_09bbaa_odBoxOk 7
      ⟨1410, 1473, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od7_67 :
    b3a_09bbaa_odBoxOk 7
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbaa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaa_pPos b3a_09bbaa_pNeg b3a_09bbaa_pPosCol b3a_09bbaa_pNegCol
      10340 10354 25170 25185 20000 7
      48 1 8 1 b3a_09bbaa_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od7_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
