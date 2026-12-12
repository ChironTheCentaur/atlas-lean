/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbCore

/-!
# Mixed Odd Chunk 7 for `[0.51735,0.5177]x[1.25925,1.26]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..8]` for `b3a_09bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbabb_od7_0 :
    b3a_09bbabb_odBoxOk 7
      ⟨64, 65, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_1 :
    b3a_09bbabb_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_2 :
    b3a_09bbabb_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_3 :
    b3a_09bbabb_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_4 :
    b3a_09bbabb_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_5 :
    b3a_09bbabb_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_6 :
    b3a_09bbabb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_7 :
    b3a_09bbabb_odBoxOk 7
      ⟨136, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_8 :
    b3a_09bbabb_odBoxOk 7
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_9 :
    b3a_09bbabb_odBoxOk 7
      ⟨138, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_10 :
    b3a_09bbabb_odBoxOk 7
      ⟨139, 140, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_11 :
    b3a_09bbabb_odBoxOk 7
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_12 :
    b3a_09bbabb_odBoxOk 7
      ⟨141, 143, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_13 :
    b3a_09bbabb_odBoxOk 7
      ⟨143, 145, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_14 :
    b3a_09bbabb_odBoxOk 7
      ⟨145, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_15 :
    b3a_09bbabb_odBoxOk 7
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_16 :
    b3a_09bbabb_odBoxOk 7
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_17 :
    b3a_09bbabb_odBoxOk 7
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_18 :
    b3a_09bbabb_odBoxOk 7
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_19 :
    b3a_09bbabb_odBoxOk 7
      ⟨155, 157, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_20 :
    b3a_09bbabb_odBoxOk 7
      ⟨157, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_21 :
    b3a_09bbabb_odBoxOk 7
      ⟨159, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_22 :
    b3a_09bbabb_odBoxOk 7
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_23 :
    b3a_09bbabb_odBoxOk 7
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_24 :
    b3a_09bbabb_odBoxOk 7
      ⟨165, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_25 :
    b3a_09bbabb_odBoxOk 7
      ⟨169, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_26 :
    b3a_09bbabb_odBoxOk 7
      ⟨173, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_27 :
    b3a_09bbabb_odBoxOk 7
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_28 :
    b3a_09bbabb_odBoxOk 7
      ⟨181, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_29 :
    b3a_09bbabb_odBoxOk 7
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_30 :
    b3a_09bbabb_odBoxOk 7
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_31 :
    b3a_09bbabb_odBoxOk 7
      ⟨193, 197, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_32 :
    b3a_09bbabb_odBoxOk 7
      ⟨197, 201, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_33 :
    b3a_09bbabb_odBoxOk 7
      ⟨201, 205, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_34 :
    b3a_09bbabb_odBoxOk 7
      ⟨205, 209, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_35 :
    b3a_09bbabb_odBoxOk 7
      ⟨209, 213, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_36 :
    b3a_09bbabb_odBoxOk 7
      ⟨213, 217, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_37 :
    b3a_09bbabb_odBoxOk 7
      ⟨217, 225, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_38 :
    b3a_09bbabb_odBoxOk 7
      ⟨225, 233, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_39 :
    b3a_09bbabb_odBoxOk 7
      ⟨233, 241, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_40 :
    b3a_09bbabb_odBoxOk 7
      ⟨241, 249, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_41 :
    b3a_09bbabb_odBoxOk 7
      ⟨249, 257, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_42 :
    b3a_09bbabb_odBoxOk 7
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_43 :
    b3a_09bbabb_odBoxOk 7
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_44 :
    b3a_09bbabb_odBoxOk 7
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_45 :
    b3a_09bbabb_odBoxOk 7
      ⟨281, 289, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_46 :
    b3a_09bbabb_odBoxOk 7
      ⟨289, 297, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_47 :
    b3a_09bbabb_odBoxOk 7
      ⟨297, 305, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_48 :
    b3a_09bbabb_odBoxOk 7
      ⟨305, 321, 16, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_49 :
    b3a_09bbabb_odBoxOk 7
      ⟨321, 337, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_50 :
    b3a_09bbabb_odBoxOk 7
      ⟨337, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_51 :
    b3a_09bbabb_odBoxOk 7
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_52 :
    b3a_09bbabb_odBoxOk 7
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_53 :
    b3a_09bbabb_odBoxOk 7
      ⟨385, 401, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_54 :
    b3a_09bbabb_odBoxOk 7
      ⟨401, 417, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_55 :
    b3a_09bbabb_odBoxOk 7
      ⟨417, 433, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_56 :
    b3a_09bbabb_odBoxOk 7
      ⟨433, 449, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_57 :
    b3a_09bbabb_odBoxOk 7
      ⟨449, 465, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_58 :
    b3a_09bbabb_odBoxOk 7
      ⟨465, 481, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_59 :
    b3a_09bbabb_odBoxOk 7
      ⟨481, 513, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_60 :
    b3a_09bbabb_odBoxOk 7
      ⟨513, 545, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_61 :
    b3a_09bbabb_odBoxOk 7
      ⟨545, 577, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_62 :
    b3a_09bbabb_odBoxOk 7
      ⟨577, 609, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_63 :
    b3a_09bbabb_odBoxOk 7
      ⟨609, 641, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_64 :
    b3a_09bbabb_odBoxOk 7
      ⟨641, 673, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_65 :
    b3a_09bbabb_odBoxOk 7
      ⟨673, 705, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_66 :
    b3a_09bbabb_odBoxOk 7
      ⟨1410, 1473, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od7_67 :
    b3a_09bbabb_odBoxOk 7
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbabb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 7
      48 1 8 1 b3a_09bbabb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od7_67 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od8_0 :
    b3a_09bbabb_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_1 :
    b3a_09bbabb_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_2 :
    b3a_09bbabb_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_3 :
    b3a_09bbabb_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_4 :
    b3a_09bbabb_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_5 :
    b3a_09bbabb_odBoxOk 8
      ⟨153, 155, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_6 :
    b3a_09bbabb_odBoxOk 8
      ⟨155, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_7 :
    b3a_09bbabb_odBoxOk 8
      ⟨157, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_8 :
    b3a_09bbabb_odBoxOk 8
      ⟨159, 161, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_9 :
    b3a_09bbabb_odBoxOk 8
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_10 :
    b3a_09bbabb_odBoxOk 8
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_11 :
    b3a_09bbabb_odBoxOk 8
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_12 :
    b3a_09bbabb_odBoxOk 8
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_13 :
    b3a_09bbabb_odBoxOk 8
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_14 :
    b3a_09bbabb_odBoxOk 8
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_15 :
    b3a_09bbabb_odBoxOk 8
      ⟨173, 177, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_16 :
    b3a_09bbabb_odBoxOk 8
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_17 :
    b3a_09bbabb_odBoxOk 8
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_18 :
    b3a_09bbabb_odBoxOk 8
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_19 :
    b3a_09bbabb_odBoxOk 8
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_20 :
    b3a_09bbabb_odBoxOk 8
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_21 :
    b3a_09bbabb_odBoxOk 8
      ⟨197, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_22 :
    b3a_09bbabb_odBoxOk 8
      ⟨201, 205, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_23 :
    b3a_09bbabb_odBoxOk 8
      ⟨205, 213, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_24 :
    b3a_09bbabb_odBoxOk 8
      ⟨213, 221, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_25 :
    b3a_09bbabb_odBoxOk 8
      ⟨221, 229, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_26 :
    b3a_09bbabb_odBoxOk 8
      ⟨229, 237, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_27 :
    b3a_09bbabb_odBoxOk 8
      ⟨237, 245, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_28 :
    b3a_09bbabb_odBoxOk 8
      ⟨245, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_29 :
    b3a_09bbabb_odBoxOk 8
      ⟨253, 261, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_30 :
    b3a_09bbabb_odBoxOk 8
      ⟨261, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_31 :
    b3a_09bbabb_odBoxOk 8
      ⟨269, 277, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_32 :
    b3a_09bbabb_odBoxOk 8
      ⟨277, 293, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_33 :
    b3a_09bbabb_odBoxOk 8
      ⟨293, 309, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_34 :
    b3a_09bbabb_odBoxOk 8
      ⟨309, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_35 :
    b3a_09bbabb_odBoxOk 8
      ⟨325, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_36 :
    b3a_09bbabb_odBoxOk 8
      ⟨341, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_37 :
    b3a_09bbabb_odBoxOk 8
      ⟨357, 373, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_38 :
    b3a_09bbabb_odBoxOk 8
      ⟨373, 389, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_39 :
    b3a_09bbabb_odBoxOk 8
      ⟨389, 405, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_40 :
    b3a_09bbabb_odBoxOk 8
      ⟨405, 437, 16, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_41 :
    b3a_09bbabb_odBoxOk 8
      ⟨437, 469, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_42 :
    b3a_09bbabb_odBoxOk 8
      ⟨469, 501, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_43 :
    b3a_09bbabb_odBoxOk 8
      ⟨501, 533, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_44 :
    b3a_09bbabb_odBoxOk 8
      ⟨533, 565, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_45 :
    b3a_09bbabb_odBoxOk 8
      ⟨565, 597, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_46 :
    b3a_09bbabb_odBoxOk 8
      ⟨597, 629, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_47 :
    b3a_09bbabb_odBoxOk 8
      ⟨629, 661, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_48 :
    b3a_09bbabb_odBoxOk 8
      ⟨661, 693, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_49 :
    b3a_09bbabb_odBoxOk 8
      ⟨693, 757, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od8_50 :
    b3a_09bbabb_odBoxOk 8
      ⟨757, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbabb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 8
      48 1 9 1 b3a_09bbabb_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od8_50 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
