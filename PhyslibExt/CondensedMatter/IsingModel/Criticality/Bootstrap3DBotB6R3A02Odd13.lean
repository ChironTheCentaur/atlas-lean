/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A02Core

/-!
# Mixed Odd Chunk 13 for `[0.517,0.51735]x[1.3985,1.39875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [14..15]` for `b6r3a_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_02_od14_0 :
    b6r3a_02_odBoxOk 14
      ⟨120, 121, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_1 :
    b6r3a_02_odBoxOk 14
      ⟨121, 122, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_2 :
    b6r3a_02_odBoxOk 14
      ⟨122, 123, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_3 :
    b6r3a_02_odBoxOk 14
      ⟨123, 124, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_4 :
    b6r3a_02_odBoxOk 14
      ⟨124, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_5 :
    b6r3a_02_odBoxOk 14
      ⟨125, 127, 8, 33, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_6 :
    b6r3a_02_odBoxOk 14
      ⟨127, 129, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_7 :
    b6r3a_02_odBoxOk 14
      ⟨129, 131, 8, 32, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_8 :
    b6r3a_02_odBoxOk 14
      ⟨131, 133, 8, 32, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_9 :
    b6r3a_02_odBoxOk 14
      ⟨133, 135, 8, 32, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_10 :
    b6r3a_02_odBoxOk 14
      ⟨135, 137, 8, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_11 :
    b6r3a_02_odBoxOk 14
      ⟨137, 139, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_12 :
    b6r3a_02_odBoxOk 14
      ⟨139, 141, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_13 :
    b6r3a_02_odBoxOk 14
      ⟨141, 143, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_14 :
    b6r3a_02_odBoxOk 14
      ⟨143, 145, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_15 :
    b6r3a_02_odBoxOk 14
      ⟨145, 147, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_16 :
    b6r3a_02_odBoxOk 14
      ⟨147, 149, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_17 :
    b6r3a_02_odBoxOk 14
      ⟨149, 151, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_18 :
    b6r3a_02_odBoxOk 14
      ⟨151, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_19 :
    b6r3a_02_odBoxOk 14
      ⟨153, 155, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_20 :
    b6r3a_02_odBoxOk 14
      ⟨155, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_21 :
    b6r3a_02_odBoxOk 14
      ⟨157, 159, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_22 :
    b6r3a_02_odBoxOk 14
      ⟨159, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_23 :
    b6r3a_02_odBoxOk 14
      ⟨161, 163, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_24 :
    b6r3a_02_odBoxOk 14
      ⟨163, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_25 :
    b6r3a_02_odBoxOk 14
      ⟨165, 169, 8, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_26 :
    b6r3a_02_odBoxOk 14
      ⟨169, 173, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_27 :
    b6r3a_02_odBoxOk 14
      ⟨173, 177, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_28 :
    b6r3a_02_odBoxOk 14
      ⟨177, 181, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_29 :
    b6r3a_02_odBoxOk 14
      ⟨181, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_30 :
    b6r3a_02_odBoxOk 14
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_31 :
    b6r3a_02_odBoxOk 14
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_32 :
    b6r3a_02_odBoxOk 14
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_33 :
    b6r3a_02_odBoxOk 14
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_34 :
    b6r3a_02_odBoxOk 14
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_35 :
    b6r3a_02_odBoxOk 14
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_36 :
    b6r3a_02_odBoxOk 14
      ⟨209, 213, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_37 :
    b6r3a_02_odBoxOk 14
      ⟨213, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_38 :
    b6r3a_02_odBoxOk 14
      ⟨217, 225, 8, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_39 :
    b6r3a_02_odBoxOk 14
      ⟨225, 233, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_40 :
    b6r3a_02_odBoxOk 14
      ⟨233, 241, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_41 :
    b6r3a_02_odBoxOk 14
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_42 :
    b6r3a_02_odBoxOk 14
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_43 :
    b6r3a_02_odBoxOk 14
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_44 :
    b6r3a_02_odBoxOk 14
      ⟨265, 273, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_45 :
    b6r3a_02_odBoxOk 14
      ⟨273, 281, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_46 :
    b6r3a_02_odBoxOk 14
      ⟨281, 289, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_47 :
    b6r3a_02_odBoxOk 14
      ⟨289, 297, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_48 :
    b6r3a_02_odBoxOk 14
      ⟨297, 305, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_49 :
    b6r3a_02_odBoxOk 14
      ⟨305, 313, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_50 :
    b6r3a_02_odBoxOk 14
      ⟨313, 321, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_51 :
    b6r3a_02_odBoxOk 14
      ⟨321, 329, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_52 :
    b6r3a_02_odBoxOk 14
      ⟨329, 337, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_53 :
    b6r3a_02_odBoxOk 14
      ⟨337, 353, 8, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_54 :
    b6r3a_02_odBoxOk 14
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od14_55 :
    b6r3a_02_odBoxOk 14
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_02_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 14
      48 1 15 1 b6r3a_02_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od14_55 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3a_02_od15_0 :
    b6r3a_02_odBoxOk 15
      ⟨128, 129, 8, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_1 :
    b6r3a_02_odBoxOk 15
      ⟨129, 130, 8, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_2 :
    b6r3a_02_odBoxOk 15
      ⟨130, 131, 8, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_3 :
    b6r3a_02_odBoxOk 15
      ⟨131, 132, 8, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_4 :
    b6r3a_02_odBoxOk 15
      ⟨132, 133, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_5 :
    b6r3a_02_odBoxOk 15
      ⟨133, 134, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_6 :
    b6r3a_02_odBoxOk 15
      ⟨134, 135, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_7 :
    b6r3a_02_odBoxOk 15
      ⟨135, 137, 8, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_8 :
    b6r3a_02_odBoxOk 15
      ⟨137, 139, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_9 :
    b6r3a_02_odBoxOk 15
      ⟨139, 141, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_10 :
    b6r3a_02_odBoxOk 15
      ⟨141, 143, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_11 :
    b6r3a_02_odBoxOk 15
      ⟨143, 145, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_12 :
    b6r3a_02_odBoxOk 15
      ⟨145, 147, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_13 :
    b6r3a_02_odBoxOk 15
      ⟨147, 149, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_14 :
    b6r3a_02_odBoxOk 15
      ⟨149, 151, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_15 :
    b6r3a_02_odBoxOk 15
      ⟨151, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_16 :
    b6r3a_02_odBoxOk 15
      ⟨153, 155, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_17 :
    b6r3a_02_odBoxOk 15
      ⟨155, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_18 :
    b6r3a_02_odBoxOk 15
      ⟨157, 159, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_19 :
    b6r3a_02_odBoxOk 15
      ⟨159, 163, 8, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_20 :
    b6r3a_02_odBoxOk 15
      ⟨163, 167, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_21 :
    b6r3a_02_odBoxOk 15
      ⟨167, 171, 8, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_22 :
    b6r3a_02_odBoxOk 15
      ⟨171, 175, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_23 :
    b6r3a_02_odBoxOk 15
      ⟨175, 179, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_24 :
    b6r3a_02_odBoxOk 15
      ⟨179, 183, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_25 :
    b6r3a_02_odBoxOk 15
      ⟨183, 187, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_26 :
    b6r3a_02_odBoxOk 15
      ⟨187, 191, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_27 :
    b6r3a_02_odBoxOk 15
      ⟨191, 195, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_28 :
    b6r3a_02_odBoxOk 15
      ⟨195, 199, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_29 :
    b6r3a_02_odBoxOk 15
      ⟨199, 203, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_30 :
    b6r3a_02_odBoxOk 15
      ⟨203, 207, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_31 :
    b6r3a_02_odBoxOk 15
      ⟨207, 211, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_32 :
    b6r3a_02_odBoxOk 15
      ⟨211, 215, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_33 :
    b6r3a_02_odBoxOk 15
      ⟨215, 219, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_34 :
    b6r3a_02_odBoxOk 15
      ⟨219, 223, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_35 :
    b6r3a_02_odBoxOk 15
      ⟨223, 227, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_36 :
    b6r3a_02_odBoxOk 15
      ⟨227, 231, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_37 :
    b6r3a_02_odBoxOk 15
      ⟨231, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_38 :
    b6r3a_02_odBoxOk 15
      ⟨235, 239, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_39 :
    b6r3a_02_odBoxOk 15
      ⟨239, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_40 :
    b6r3a_02_odBoxOk 15
      ⟨243, 247, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_41 :
    b6r3a_02_odBoxOk 15
      ⟨247, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_42 :
    b6r3a_02_odBoxOk 15
      ⟨251, 255, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_43 :
    b6r3a_02_odBoxOk 15
      ⟨255, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_44 :
    b6r3a_02_odBoxOk 15
      ⟨259, 263, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_45 :
    b6r3a_02_odBoxOk 15
      ⟨263, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_46 :
    b6r3a_02_odBoxOk 15
      ⟨267, 271, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_47 :
    b6r3a_02_odBoxOk 15
      ⟨271, 275, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_48 :
    b6r3a_02_odBoxOk 15
      ⟨275, 279, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_49 :
    b6r3a_02_odBoxOk 15
      ⟨279, 283, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_50 :
    b6r3a_02_odBoxOk 15
      ⟨283, 291, 8, 13, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_51 :
    b6r3a_02_odBoxOk 15
      ⟨291, 299, 8, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_52 :
    b6r3a_02_odBoxOk 15
      ⟨299, 307, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_53 :
    b6r3a_02_odBoxOk 15
      ⟨307, 315, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_54 :
    b6r3a_02_odBoxOk 15
      ⟨315, 323, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_55 :
    b6r3a_02_odBoxOk 15
      ⟨323, 331, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_56 :
    b6r3a_02_odBoxOk 15
      ⟨331, 339, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_57 :
    b6r3a_02_odBoxOk 15
      ⟨339, 347, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_58 :
    b6r3a_02_odBoxOk 15
      ⟨347, 355, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_59 :
    b6r3a_02_odBoxOk 15
      ⟨355, 363, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_60 :
    b6r3a_02_odBoxOk 15
      ⟨363, 371, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_61 :
    b6r3a_02_odBoxOk 15
      ⟨742, 755, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od15_62 :
    b6r3a_02_odBoxOk 15
      ⟨755, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_02_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 15
      48 1 16 1 b6r3a_02_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od15_62 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
