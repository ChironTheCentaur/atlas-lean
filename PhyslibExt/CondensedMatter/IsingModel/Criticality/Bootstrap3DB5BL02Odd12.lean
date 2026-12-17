/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL02Core

/-!
# Mixed Odd Chunk 12 for `[0.517,0.5177]x[1.385375,1.386313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..15]` for `b5bl_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_02_od13_0 :
    b5bl_02_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_1 :
    b5bl_02_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_2 :
    b5bl_02_odBoxOk 13
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_3 :
    b5bl_02_odBoxOk 13
      ⟨117, 119, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_4 :
    b5bl_02_odBoxOk 13
      ⟨119, 121, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_5 :
    b5bl_02_odBoxOk 13
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_6 :
    b5bl_02_odBoxOk 13
      ⟨123, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_7 :
    b5bl_02_odBoxOk 13
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_8 :
    b5bl_02_odBoxOk 13
      ⟨127, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_9 :
    b5bl_02_odBoxOk 13
      ⟨129, 131, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_10 :
    b5bl_02_odBoxOk 13
      ⟨131, 133, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_11 :
    b5bl_02_odBoxOk 13
      ⟨133, 135, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_12 :
    b5bl_02_odBoxOk 13
      ⟨135, 137, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_13 :
    b5bl_02_odBoxOk 13
      ⟨137, 141, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_14 :
    b5bl_02_odBoxOk 13
      ⟨141, 145, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_15 :
    b5bl_02_odBoxOk 13
      ⟨145, 149, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_16 :
    b5bl_02_odBoxOk 13
      ⟨149, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_17 :
    b5bl_02_odBoxOk 13
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_18 :
    b5bl_02_odBoxOk 13
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_19 :
    b5bl_02_odBoxOk 13
      ⟨161, 165, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_20 :
    b5bl_02_odBoxOk 13
      ⟨165, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_21 :
    b5bl_02_odBoxOk 13
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_22 :
    b5bl_02_odBoxOk 13
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_23 :
    b5bl_02_odBoxOk 13
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_24 :
    b5bl_02_odBoxOk 13
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_25 :
    b5bl_02_odBoxOk 13
      ⟨185, 193, 8, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_26 :
    b5bl_02_odBoxOk 13
      ⟨193, 201, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_27 :
    b5bl_02_odBoxOk 13
      ⟨201, 209, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_28 :
    b5bl_02_odBoxOk 13
      ⟨209, 217, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_29 :
    b5bl_02_odBoxOk 13
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_30 :
    b5bl_02_odBoxOk 13
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_31 :
    b5bl_02_odBoxOk 13
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_32 :
    b5bl_02_odBoxOk 13
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_33 :
    b5bl_02_odBoxOk 13
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_34 :
    b5bl_02_odBoxOk 13
      ⟨257, 265, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_35 :
    b5bl_02_odBoxOk 13
      ⟨265, 281, 8, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_36 :
    b5bl_02_odBoxOk 13
      ⟨281, 297, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_37 :
    b5bl_02_odBoxOk 13
      ⟨297, 313, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_38 :
    b5bl_02_odBoxOk 13
      ⟨313, 329, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_39 :
    b5bl_02_odBoxOk 13
      ⟨329, 345, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_40 :
    b5bl_02_odBoxOk 13
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od13_41 :
    b5bl_02_odBoxOk 13
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_02_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 13
      48 1 14 1 b5bl_02_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od13_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_02_od14_0 :
    b5bl_02_odBoxOk 14
      ⟨120, 121, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_1 :
    b5bl_02_odBoxOk 14
      ⟨121, 122, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_2 :
    b5bl_02_odBoxOk 14
      ⟨122, 123, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_3 :
    b5bl_02_odBoxOk 14
      ⟨123, 124, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_4 :
    b5bl_02_odBoxOk 14
      ⟨62, 63, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_5 :
    b5bl_02_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_6 :
    b5bl_02_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_7 :
    b5bl_02_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_8 :
    b5bl_02_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_9 :
    b5bl_02_odBoxOk 14
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_10 :
    b5bl_02_odBoxOk 14
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_11 :
    b5bl_02_odBoxOk 14
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_12 :
    b5bl_02_odBoxOk 14
      ⟨70, 71, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_13 :
    b5bl_02_odBoxOk 14
      ⟨71, 73, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_14 :
    b5bl_02_odBoxOk 14
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_15 :
    b5bl_02_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_16 :
    b5bl_02_odBoxOk 14
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_17 :
    b5bl_02_odBoxOk 14
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_18 :
    b5bl_02_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_19 :
    b5bl_02_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_20 :
    b5bl_02_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_21 :
    b5bl_02_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_22 :
    b5bl_02_odBoxOk 14
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_23 :
    b5bl_02_odBoxOk 14
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_24 :
    b5bl_02_odBoxOk 14
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_25 :
    b5bl_02_odBoxOk 14
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_26 :
    b5bl_02_odBoxOk 14
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_27 :
    b5bl_02_odBoxOk 14
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_28 :
    b5bl_02_odBoxOk 14
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_29 :
    b5bl_02_odBoxOk 14
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_30 :
    b5bl_02_odBoxOk 14
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_31 :
    b5bl_02_odBoxOk 14
      ⟨107, 111, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_32 :
    b5bl_02_odBoxOk 14
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_33 :
    b5bl_02_odBoxOk 14
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_34 :
    b5bl_02_odBoxOk 14
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_35 :
    b5bl_02_odBoxOk 14
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_36 :
    b5bl_02_odBoxOk 14
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_37 :
    b5bl_02_odBoxOk 14
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_38 :
    b5bl_02_odBoxOk 14
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_39 :
    b5bl_02_odBoxOk 14
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_40 :
    b5bl_02_odBoxOk 14
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_41 :
    b5bl_02_odBoxOk 14
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_42 :
    b5bl_02_odBoxOk 14
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_43 :
    b5bl_02_odBoxOk 14
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_44 :
    b5bl_02_odBoxOk 14
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_45 :
    b5bl_02_odBoxOk 14
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_46 :
    b5bl_02_odBoxOk 14
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_47 :
    b5bl_02_odBoxOk 14
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_48 :
    b5bl_02_odBoxOk 14
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_49 :
    b5bl_02_odBoxOk 14
      ⟨179, 183, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_50 :
    b5bl_02_odBoxOk 14
      ⟨183, 191, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od14_51 :
    b5bl_02_odBoxOk 14
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_02_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 14
      48 1 15 1 b5bl_02_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od14_51 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_02_od15_0 :
    b5bl_02_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_1 :
    b5bl_02_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_2 :
    b5bl_02_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_3 :
    b5bl_02_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_4 :
    b5bl_02_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_5 :
    b5bl_02_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_6 :
    b5bl_02_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_7 :
    b5bl_02_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_8 :
    b5bl_02_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_9 :
    b5bl_02_odBoxOk 15
      ⟨73, 75, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_10 :
    b5bl_02_odBoxOk 15
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_11 :
    b5bl_02_odBoxOk 15
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_12 :
    b5bl_02_odBoxOk 15
      ⟨79, 81, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_13 :
    b5bl_02_odBoxOk 15
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_14 :
    b5bl_02_odBoxOk 15
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_15 :
    b5bl_02_odBoxOk 15
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_16 :
    b5bl_02_odBoxOk 15
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_17 :
    b5bl_02_odBoxOk 15
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_18 :
    b5bl_02_odBoxOk 15
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_19 :
    b5bl_02_odBoxOk 15
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_20 :
    b5bl_02_odBoxOk 15
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_21 :
    b5bl_02_odBoxOk 15
      ⟨97, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_22 :
    b5bl_02_odBoxOk 15
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_23 :
    b5bl_02_odBoxOk 15
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_24 :
    b5bl_02_odBoxOk 15
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_25 :
    b5bl_02_odBoxOk 15
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_26 :
    b5bl_02_odBoxOk 15
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_27 :
    b5bl_02_odBoxOk 15
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_28 :
    b5bl_02_odBoxOk 15
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_29 :
    b5bl_02_odBoxOk 15
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_30 :
    b5bl_02_odBoxOk 15
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_31 :
    b5bl_02_odBoxOk 15
      ⟨137, 145, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_32 :
    b5bl_02_odBoxOk 15
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_33 :
    b5bl_02_odBoxOk 15
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_34 :
    b5bl_02_odBoxOk 15
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_35 :
    b5bl_02_odBoxOk 15
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_36 :
    b5bl_02_odBoxOk 15
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_02_od15_37 :
    b5bl_02_odBoxOk 15
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_02_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_pPos b5bl_02_pNeg b5bl_02_pPosCol b5bl_02_pNegCol
      41360 41416 110830 110905 80000 15
      48 1 16 1 b5bl_02_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_02_od15_37 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
