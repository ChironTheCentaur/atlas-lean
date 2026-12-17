/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL05aCore

/-!
# Mixed Odd Chunk 13 for `[0.5177,0.51805]x[1.384437,1.385375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [20..30]` for `b5bl_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_05a_od20_0 :
    b5bl_05a_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_1 :
    b5bl_05a_odBoxOk 20
      ⟨85, 86, 4, 27, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_2 :
    b5bl_05a_odBoxOk 20
      ⟨86, 87, 4, 27, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_3 :
    b5bl_05a_odBoxOk 20
      ⟨87, 89, 4, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_4 :
    b5bl_05a_odBoxOk 20
      ⟨89, 91, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_5 :
    b5bl_05a_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_6 :
    b5bl_05a_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_7 :
    b5bl_05a_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_8 :
    b5bl_05a_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_9 :
    b5bl_05a_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_10 :
    b5bl_05a_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_11 :
    b5bl_05a_odBoxOk 20
      ⟨103, 107, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_12 :
    b5bl_05a_odBoxOk 20
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_13 :
    b5bl_05a_odBoxOk 20
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_14 :
    b5bl_05a_odBoxOk 20
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_15 :
    b5bl_05a_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_16 :
    b5bl_05a_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_17 :
    b5bl_05a_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_18 :
    b5bl_05a_odBoxOk 20
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_19 :
    b5bl_05a_odBoxOk 20
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_20 :
    b5bl_05a_odBoxOk 20
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_21 :
    b5bl_05a_odBoxOk 20
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_22 :
    b5bl_05a_odBoxOk 20
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_23 :
    b5bl_05a_odBoxOk 20
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_24 :
    b5bl_05a_odBoxOk 20
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_25 :
    b5bl_05a_odBoxOk 20
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_26 :
    b5bl_05a_odBoxOk 20
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_27 :
    b5bl_05a_odBoxOk 20
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_28 :
    b5bl_05a_odBoxOk 20
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_29 :
    b5bl_05a_odBoxOk 20
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_30 :
    b5bl_05a_odBoxOk 20
      ⟨179, 187, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od20_31 :
    b5bl_05a_odBoxOk 20
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_05a_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05a_pPos b5bl_05a_pNeg b5bl_05a_pPosCol b5bl_05a_pNegCol
      41416 41444 110755 110830 80000 20
      48 1 21 1 b5bl_05a_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od20_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_05a_od21_0 :
    b5bl_05a_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_1 :
    b5bl_05a_odBoxOk 21
      ⟨90, 91, 4, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_2 :
    b5bl_05a_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_3 :
    b5bl_05a_odBoxOk 21
      ⟨46, 47, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_4 :
    b5bl_05a_odBoxOk 21
      ⟨47, 48, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_5 :
    b5bl_05a_odBoxOk 21
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_6 :
    b5bl_05a_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_7 :
    b5bl_05a_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_8 :
    b5bl_05a_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_9 :
    b5bl_05a_odBoxOk 21
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_10 :
    b5bl_05a_odBoxOk 21
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_11 :
    b5bl_05a_odBoxOk 21
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_12 :
    b5bl_05a_odBoxOk 21
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_13 :
    b5bl_05a_odBoxOk 21
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_14 :
    b5bl_05a_odBoxOk 21
      ⟨57, 59, 2, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_15 :
    b5bl_05a_odBoxOk 21
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_16 :
    b5bl_05a_odBoxOk 21
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_17 :
    b5bl_05a_odBoxOk 21
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_18 :
    b5bl_05a_odBoxOk 21
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_19 :
    b5bl_05a_odBoxOk 21
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_20 :
    b5bl_05a_odBoxOk 21
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_21 :
    b5bl_05a_odBoxOk 21
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_22 :
    b5bl_05a_odBoxOk 21
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_23 :
    b5bl_05a_odBoxOk 21
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_24 :
    b5bl_05a_odBoxOk 21
      ⟨77, 81, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_25 :
    b5bl_05a_odBoxOk 21
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_26 :
    b5bl_05a_odBoxOk 21
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_27 :
    b5bl_05a_odBoxOk 21
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od21_28 :
    b5bl_05a_odBoxOk 21
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_05a_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05a_pPos b5bl_05a_pNeg b5bl_05a_pPosCol b5bl_05a_pNegCol
      41416 41444 110755 110830 80000 21
      48 1 22 1 b5bl_05a_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od21_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_05a_od22_0 :
    b5bl_05a_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_1 :
    b5bl_05a_odBoxOk 22
      ⟨93, 94, 4, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_2 :
    b5bl_05a_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_3 :
    b5bl_05a_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_4 :
    b5bl_05a_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_5 :
    b5bl_05a_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_6 :
    b5bl_05a_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_7 :
    b5bl_05a_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_8 :
    b5bl_05a_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_9 :
    b5bl_05a_odBoxOk 22
      ⟨107, 111, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_10 :
    b5bl_05a_odBoxOk 22
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_11 :
    b5bl_05a_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_12 :
    b5bl_05a_odBoxOk 22
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_13 :
    b5bl_05a_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_14 :
    b5bl_05a_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_15 :
    b5bl_05a_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_16 :
    b5bl_05a_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_17 :
    b5bl_05a_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_18 :
    b5bl_05a_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_19 :
    b5bl_05a_odBoxOk 22
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_20 :
    b5bl_05a_odBoxOk 22
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_21 :
    b5bl_05a_odBoxOk 22
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_22 :
    b5bl_05a_odBoxOk 22
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_23 :
    b5bl_05a_odBoxOk 22
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_24 :
    b5bl_05a_odBoxOk 22
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_25 :
    b5bl_05a_odBoxOk 22
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_26 :
    b5bl_05a_odBoxOk 22
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_27 :
    b5bl_05a_odBoxOk 22
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od22_28 :
    b5bl_05a_odBoxOk 22
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_05a_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05a_pPos b5bl_05a_pNeg b5bl_05a_pPosCol b5bl_05a_pNegCol
      41416 41444 110755 110830 80000 22
      48 1 23 1 b5bl_05a_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od22_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_05a_od23_0 :
    b5bl_05a_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_1 :
    b5bl_05a_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_2 :
    b5bl_05a_odBoxOk 23
      ⟨99, 101, 4, 24, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_3 :
    b5bl_05a_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_4 :
    b5bl_05a_odBoxOk 23
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_5 :
    b5bl_05a_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_6 :
    b5bl_05a_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_7 :
    b5bl_05a_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_8 :
    b5bl_05a_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_9 :
    b5bl_05a_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_10 :
    b5bl_05a_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_11 :
    b5bl_05a_odBoxOk 23
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_12 :
    b5bl_05a_odBoxOk 23
      ⟨119, 123, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_13 :
    b5bl_05a_odBoxOk 23
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_14 :
    b5bl_05a_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_15 :
    b5bl_05a_odBoxOk 23
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_16 :
    b5bl_05a_odBoxOk 23
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_17 :
    b5bl_05a_odBoxOk 23
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_18 :
    b5bl_05a_odBoxOk 23
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_19 :
    b5bl_05a_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_20 :
    b5bl_05a_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_21 :
    b5bl_05a_odBoxOk 23
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_22 :
    b5bl_05a_odBoxOk 23
      ⟨159, 167, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_23 :
    b5bl_05a_odBoxOk 23
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_24 :
    b5bl_05a_odBoxOk 23
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od23_25 :
    b5bl_05a_odBoxOk 23
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_05a_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05a_pPos b5bl_05a_pNeg b5bl_05a_pPosCol b5bl_05a_pNegCol
      41416 41444 110755 110830 80000 23
      48 1 24 1 b5bl_05a_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od23_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_05a_od24_0 :
    b5bl_05a_odBoxOk 24
      ⟨100, 101, 4, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_1 :
    b5bl_05a_odBoxOk 24
      ⟨101, 103, 4, 23, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_2 :
    b5bl_05a_odBoxOk 24
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_3 :
    b5bl_05a_odBoxOk 24
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_4 :
    b5bl_05a_odBoxOk 24
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_5 :
    b5bl_05a_odBoxOk 24
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_6 :
    b5bl_05a_odBoxOk 24
      ⟨111, 115, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_7 :
    b5bl_05a_odBoxOk 24
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_8 :
    b5bl_05a_odBoxOk 24
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_9 :
    b5bl_05a_odBoxOk 24
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_10 :
    b5bl_05a_odBoxOk 24
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_11 :
    b5bl_05a_odBoxOk 24
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_12 :
    b5bl_05a_odBoxOk 24
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_13 :
    b5bl_05a_odBoxOk 24
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_14 :
    b5bl_05a_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_15 :
    b5bl_05a_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_16 :
    b5bl_05a_odBoxOk 24
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_17 :
    b5bl_05a_odBoxOk 24
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_18 :
    b5bl_05a_odBoxOk 24
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_19 :
    b5bl_05a_odBoxOk 24
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_20 :
    b5bl_05a_odBoxOk 24
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_21 :
    b5bl_05a_odBoxOk 24
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_22 :
    b5bl_05a_odBoxOk 24
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od24_23 :
    b5bl_05a_odBoxOk 24
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_05a_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05a_pPos b5bl_05a_pNeg b5bl_05a_pPosCol b5bl_05a_pNegCol
      41416 41444 110755 110830 80000 24
      48 1 25 1 b5bl_05a_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od24_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_05a_od25_0 :
    b5bl_05a_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_1 :
    b5bl_05a_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_2 :
    b5bl_05a_odBoxOk 25
      ⟨107, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_3 :
    b5bl_05a_odBoxOk 25
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_4 :
    b5bl_05a_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_5 :
    b5bl_05a_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_6 :
    b5bl_05a_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_7 :
    b5bl_05a_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_8 :
    b5bl_05a_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_9 :
    b5bl_05a_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_10 :
    b5bl_05a_odBoxOk 25
      ⟨123, 127, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_11 :
    b5bl_05a_odBoxOk 25
      ⟨127, 131, 4, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_12 :
    b5bl_05a_odBoxOk 25
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_13 :
    b5bl_05a_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_14 :
    b5bl_05a_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_15 :
    b5bl_05a_odBoxOk 25
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_16 :
    b5bl_05a_odBoxOk 25
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_17 :
    b5bl_05a_odBoxOk 25
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_18 :
    b5bl_05a_odBoxOk 25
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_19 :
    b5bl_05a_odBoxOk 25
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_20 :
    b5bl_05a_odBoxOk 25
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_21 :
    b5bl_05a_odBoxOk 25
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_22 :
    b5bl_05a_odBoxOk 25
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od25_23 :
    b5bl_05a_odBoxOk 25
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_05a_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05a_pPos b5bl_05a_pNeg b5bl_05a_pPosCol b5bl_05a_pNegCol
      41416 41444 110755 110830 80000 25
      48 1 26 1 b5bl_05a_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od25_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_05a_od26_0 :
    b5bl_05a_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_1 :
    b5bl_05a_odBoxOk 26
      ⟨55, 56, 2, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_2 :
    b5bl_05a_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_3 :
    b5bl_05a_odBoxOk 26
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_4 :
    b5bl_05a_odBoxOk 26
      ⟨29, 30, 1, 19, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_5 :
    b5bl_05a_odBoxOk 26
      ⟨30, 31, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_6 :
    b5bl_05a_odBoxOk 26
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_7 :
    b5bl_05a_odBoxOk 26
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_8 :
    b5bl_05a_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_9 :
    b5bl_05a_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_10 :
    b5bl_05a_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_11 :
    b5bl_05a_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_12 :
    b5bl_05a_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_13 :
    b5bl_05a_odBoxOk 26
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_14 :
    b5bl_05a_odBoxOk 26
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_15 :
    b5bl_05a_odBoxOk 26
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_16 :
    b5bl_05a_odBoxOk 26
      ⟨41, 43, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_17 :
    b5bl_05a_odBoxOk 26
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_18 :
    b5bl_05a_odBoxOk 26
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od26_19 :
    b5bl_05a_odBoxOk 26
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_05a_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05a_pPos b5bl_05a_pNeg b5bl_05a_pPosCol b5bl_05a_pNegCol
      41416 41444 110755 110830 80000 26
      48 1 27 1 b5bl_05a_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od26_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_05a_od27_0 :
    b5bl_05a_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_1 :
    b5bl_05a_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_2 :
    b5bl_05a_odBoxOk 27
      ⟨115, 117, 4, 20, 12, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_3 :
    b5bl_05a_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_4 :
    b5bl_05a_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_5 :
    b5bl_05a_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_6 :
    b5bl_05a_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_7 :
    b5bl_05a_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_8 :
    b5bl_05a_odBoxOk 27
      ⟨127, 131, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_9 :
    b5bl_05a_odBoxOk 27
      ⟨131, 135, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_10 :
    b5bl_05a_odBoxOk 27
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_11 :
    b5bl_05a_odBoxOk 27
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_12 :
    b5bl_05a_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_13 :
    b5bl_05a_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_14 :
    b5bl_05a_odBoxOk 27
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_15 :
    b5bl_05a_odBoxOk 27
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_16 :
    b5bl_05a_odBoxOk 27
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_17 :
    b5bl_05a_odBoxOk 27
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_18 :
    b5bl_05a_odBoxOk 27
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_19 :
    b5bl_05a_odBoxOk 27
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_20 :
    b5bl_05a_odBoxOk 27
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od27_21 :
    b5bl_05a_odBoxOk 27
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_05a_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05a_pPos b5bl_05a_pNeg b5bl_05a_pPosCol b5bl_05a_pNegCol
      41416 41444 110755 110830 80000 27
      48 1 28 1 b5bl_05a_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od27_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_05a_od28_0 :
    b5bl_05a_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_1 :
    b5bl_05a_odBoxOk 28
      ⟨59, 60, 2, 19, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_2 :
    b5bl_05a_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_3 :
    b5bl_05a_odBoxOk 28
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_4 :
    b5bl_05a_odBoxOk 28
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_5 :
    b5bl_05a_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_6 :
    b5bl_05a_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_7 :
    b5bl_05a_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_8 :
    b5bl_05a_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_9 :
    b5bl_05a_odBoxOk 28
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_10 :
    b5bl_05a_odBoxOk 28
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_11 :
    b5bl_05a_odBoxOk 28
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_12 :
    b5bl_05a_odBoxOk 28
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_13 :
    b5bl_05a_odBoxOk 28
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_14 :
    b5bl_05a_odBoxOk 28
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_15 :
    b5bl_05a_odBoxOk 28
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_16 :
    b5bl_05a_odBoxOk 28
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od28_17 :
    b5bl_05a_odBoxOk 28
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_05a_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05a_pPos b5bl_05a_pNeg b5bl_05a_pPosCol b5bl_05a_pNegCol
      41416 41444 110755 110830 80000 28
      48 1 29 1 b5bl_05a_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od28_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_05a_od29_0 :
    b5bl_05a_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_1 :
    b5bl_05a_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_2 :
    b5bl_05a_odBoxOk 29
      ⟨123, 125, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_3 :
    b5bl_05a_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_4 :
    b5bl_05a_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_5 :
    b5bl_05a_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_6 :
    b5bl_05a_odBoxOk 29
      ⟨131, 135, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_7 :
    b5bl_05a_odBoxOk 29
      ⟨135, 139, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_8 :
    b5bl_05a_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_9 :
    b5bl_05a_odBoxOk 29
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_10 :
    b5bl_05a_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_11 :
    b5bl_05a_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_12 :
    b5bl_05a_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_13 :
    b5bl_05a_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_14 :
    b5bl_05a_odBoxOk 29
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_15 :
    b5bl_05a_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_16 :
    b5bl_05a_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_17 :
    b5bl_05a_odBoxOk 29
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_18 :
    b5bl_05a_odBoxOk 29
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od29_19 :
    b5bl_05a_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_05a_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05a_pPos b5bl_05a_pNeg b5bl_05a_pPosCol b5bl_05a_pNegCol
      41416 41444 110755 110830 80000 29
      48 1 30 1 b5bl_05a_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od29_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_05a_od30_0 :
    b5bl_05a_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_1 :
    b5bl_05a_odBoxOk 30
      ⟨63, 64, 2, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_2 :
    b5bl_05a_odBoxOk 30
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_3 :
    b5bl_05a_odBoxOk 30
      ⟨65, 67, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_4 :
    b5bl_05a_odBoxOk 30
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_5 :
    b5bl_05a_odBoxOk 30
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_6 :
    b5bl_05a_odBoxOk 30
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_7 :
    b5bl_05a_odBoxOk 30
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_8 :
    b5bl_05a_odBoxOk 30
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_9 :
    b5bl_05a_odBoxOk 30
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_10 :
    b5bl_05a_odBoxOk 30
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_11 :
    b5bl_05a_odBoxOk 30
      ⟨81, 85, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_12 :
    b5bl_05a_odBoxOk 30
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_13 :
    b5bl_05a_odBoxOk 30
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05a_od30_14 :
    b5bl_05a_odBoxOk 30
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_05a_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05a_pPos b5bl_05a_pNeg b5bl_05a_pPosCol b5bl_05a_pNegCol
      41416 41444 110755 110830 80000 30
      48 1 31 1 b5bl_05a_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05a_od30_14 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
