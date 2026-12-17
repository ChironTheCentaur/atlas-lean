/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbCore

/-!
# Mixed Odd Chunk 12 for `[0.51805,0.5184]x[1.383969,1.384437]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..21]` for `b5bl_04bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04bb_od15_0 :
    b5bl_04bb_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_1 :
    b5bl_04bb_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_2 :
    b5bl_04bb_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_3 :
    b5bl_04bb_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_4 :
    b5bl_04bb_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_5 :
    b5bl_04bb_odBoxOk 15
      ⟨69, 70, 4, 31, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_6 :
    b5bl_04bb_odBoxOk 15
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_7 :
    b5bl_04bb_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_8 :
    b5bl_04bb_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_9 :
    b5bl_04bb_odBoxOk 15
      ⟨73, 75, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_10 :
    b5bl_04bb_odBoxOk 15
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_11 :
    b5bl_04bb_odBoxOk 15
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_12 :
    b5bl_04bb_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_13 :
    b5bl_04bb_odBoxOk 15
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_14 :
    b5bl_04bb_odBoxOk 15
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_15 :
    b5bl_04bb_odBoxOk 15
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_16 :
    b5bl_04bb_odBoxOk 15
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_17 :
    b5bl_04bb_odBoxOk 15
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_18 :
    b5bl_04bb_odBoxOk 15
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_19 :
    b5bl_04bb_odBoxOk 15
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_20 :
    b5bl_04bb_odBoxOk 15
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_21 :
    b5bl_04bb_odBoxOk 15
      ⟨97, 101, 4, 24, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_22 :
    b5bl_04bb_odBoxOk 15
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_23 :
    b5bl_04bb_odBoxOk 15
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_24 :
    b5bl_04bb_odBoxOk 15
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_25 :
    b5bl_04bb_odBoxOk 15
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_26 :
    b5bl_04bb_odBoxOk 15
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_27 :
    b5bl_04bb_odBoxOk 15
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_28 :
    b5bl_04bb_odBoxOk 15
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_29 :
    b5bl_04bb_odBoxOk 15
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_30 :
    b5bl_04bb_odBoxOk 15
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_31 :
    b5bl_04bb_odBoxOk 15
      ⟨137, 145, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_32 :
    b5bl_04bb_odBoxOk 15
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_33 :
    b5bl_04bb_odBoxOk 15
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_34 :
    b5bl_04bb_odBoxOk 15
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_35 :
    b5bl_04bb_odBoxOk 15
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_36 :
    b5bl_04bb_odBoxOk 15
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od15_37 :
    b5bl_04bb_odBoxOk 15
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_04bb_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 15
      48 1 16 1 b5bl_04bb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od15_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_04bb_od16_0 :
    b5bl_04bb_odBoxOk 16
      ⟨68, 69, 4, 31, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_1 :
    b5bl_04bb_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_2 :
    b5bl_04bb_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_3 :
    b5bl_04bb_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_4 :
    b5bl_04bb_odBoxOk 16
      ⟨72, 73, 4, 30, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_5 :
    b5bl_04bb_odBoxOk 16
      ⟨73, 74, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_6 :
    b5bl_04bb_odBoxOk 16
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_7 :
    b5bl_04bb_odBoxOk 16
      ⟨75, 77, 4, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_8 :
    b5bl_04bb_odBoxOk 16
      ⟨77, 79, 4, 29, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_9 :
    b5bl_04bb_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_10 :
    b5bl_04bb_odBoxOk 16
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_11 :
    b5bl_04bb_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_12 :
    b5bl_04bb_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_13 :
    b5bl_04bb_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_14 :
    b5bl_04bb_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_15 :
    b5bl_04bb_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_16 :
    b5bl_04bb_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_17 :
    b5bl_04bb_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_18 :
    b5bl_04bb_odBoxOk 16
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_19 :
    b5bl_04bb_odBoxOk 16
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_20 :
    b5bl_04bb_odBoxOk 16
      ⟨101, 105, 4, 23, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_21 :
    b5bl_04bb_odBoxOk 16
      ⟨105, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_22 :
    b5bl_04bb_odBoxOk 16
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_23 :
    b5bl_04bb_odBoxOk 16
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_24 :
    b5bl_04bb_odBoxOk 16
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_25 :
    b5bl_04bb_odBoxOk 16
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_26 :
    b5bl_04bb_odBoxOk 16
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_27 :
    b5bl_04bb_odBoxOk 16
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_28 :
    b5bl_04bb_odBoxOk 16
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_29 :
    b5bl_04bb_odBoxOk 16
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_30 :
    b5bl_04bb_odBoxOk 16
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_31 :
    b5bl_04bb_odBoxOk 16
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_32 :
    b5bl_04bb_odBoxOk 16
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_33 :
    b5bl_04bb_odBoxOk 16
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_34 :
    b5bl_04bb_odBoxOk 16
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_35 :
    b5bl_04bb_odBoxOk 16
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_36 :
    b5bl_04bb_odBoxOk 16
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_37 :
    b5bl_04bb_odBoxOk 16
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_38 :
    b5bl_04bb_odBoxOk 16
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_39 :
    b5bl_04bb_odBoxOk 16
      ⟨177, 181, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_40 :
    b5bl_04bb_odBoxOk 16
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od16_41 :
    b5bl_04bb_odBoxOk 16
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_04bb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 16
      48 1 17 1 b5bl_04bb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od16_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_04bb_od17_0 :
    b5bl_04bb_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_1 :
    b5bl_04bb_odBoxOk 17
      ⟨73, 74, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_2 :
    b5bl_04bb_odBoxOk 17
      ⟨74, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_3 :
    b5bl_04bb_odBoxOk 17
      ⟨75, 76, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_4 :
    b5bl_04bb_odBoxOk 17
      ⟨76, 77, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_5 :
    b5bl_04bb_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_6 :
    b5bl_04bb_odBoxOk 17
      ⟨39, 40, 2, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_7 :
    b5bl_04bb_odBoxOk 17
      ⟨40, 41, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_8 :
    b5bl_04bb_odBoxOk 17
      ⟨41, 42, 2, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_9 :
    b5bl_04bb_odBoxOk 17
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_10 :
    b5bl_04bb_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_11 :
    b5bl_04bb_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_12 :
    b5bl_04bb_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_13 :
    b5bl_04bb_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_14 :
    b5bl_04bb_odBoxOk 17
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_15 :
    b5bl_04bb_odBoxOk 17
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_16 :
    b5bl_04bb_odBoxOk 17
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_17 :
    b5bl_04bb_odBoxOk 17
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_18 :
    b5bl_04bb_odBoxOk 17
      ⟨51, 53, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_19 :
    b5bl_04bb_odBoxOk 17
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_20 :
    b5bl_04bb_odBoxOk 17
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_21 :
    b5bl_04bb_odBoxOk 17
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_22 :
    b5bl_04bb_odBoxOk 17
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_23 :
    b5bl_04bb_odBoxOk 17
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_24 :
    b5bl_04bb_odBoxOk 17
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_25 :
    b5bl_04bb_odBoxOk 17
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_26 :
    b5bl_04bb_odBoxOk 17
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_27 :
    b5bl_04bb_odBoxOk 17
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_28 :
    b5bl_04bb_odBoxOk 17
      ⟨71, 75, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_29 :
    b5bl_04bb_odBoxOk 17
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_30 :
    b5bl_04bb_odBoxOk 17
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_31 :
    b5bl_04bb_odBoxOk 17
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_32 :
    b5bl_04bb_odBoxOk 17
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od17_33 :
    b5bl_04bb_odBoxOk 17
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_04bb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 17
      48 1 18 1 b5bl_04bb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od17_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_04bb_od18_0 :
    b5bl_04bb_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_1 :
    b5bl_04bb_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_2 :
    b5bl_04bb_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_3 :
    b5bl_04bb_odBoxOk 18
      ⟨79, 80, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_4 :
    b5bl_04bb_odBoxOk 18
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_5 :
    b5bl_04bb_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_6 :
    b5bl_04bb_odBoxOk 18
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_7 :
    b5bl_04bb_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_8 :
    b5bl_04bb_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_9 :
    b5bl_04bb_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_10 :
    b5bl_04bb_odBoxOk 18
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_11 :
    b5bl_04bb_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_12 :
    b5bl_04bb_odBoxOk 18
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_13 :
    b5bl_04bb_odBoxOk 18
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_14 :
    b5bl_04bb_odBoxOk 18
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_15 :
    b5bl_04bb_odBoxOk 18
      ⟨101, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_16 :
    b5bl_04bb_odBoxOk 18
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_17 :
    b5bl_04bb_odBoxOk 18
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_18 :
    b5bl_04bb_odBoxOk 18
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_19 :
    b5bl_04bb_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_20 :
    b5bl_04bb_odBoxOk 18
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_21 :
    b5bl_04bb_odBoxOk 18
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_22 :
    b5bl_04bb_odBoxOk 18
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_23 :
    b5bl_04bb_odBoxOk 18
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_24 :
    b5bl_04bb_odBoxOk 18
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_25 :
    b5bl_04bb_odBoxOk 18
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_26 :
    b5bl_04bb_odBoxOk 18
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_27 :
    b5bl_04bb_odBoxOk 18
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_28 :
    b5bl_04bb_odBoxOk 18
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_29 :
    b5bl_04bb_odBoxOk 18
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_30 :
    b5bl_04bb_odBoxOk 18
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_31 :
    b5bl_04bb_odBoxOk 18
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_32 :
    b5bl_04bb_odBoxOk 18
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_33 :
    b5bl_04bb_odBoxOk 18
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_34 :
    b5bl_04bb_odBoxOk 18
      ⟨177, 181, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_35 :
    b5bl_04bb_odBoxOk 18
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od18_36 :
    b5bl_04bb_odBoxOk 18
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_04bb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 18
      48 1 19 1 b5bl_04bb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od18_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_04bb_od19_0 :
    b5bl_04bb_odBoxOk 19
      ⟨40, 41, 2, 28, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_1 :
    b5bl_04bb_odBoxOk 19
      ⟨82, 83, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_2 :
    b5bl_04bb_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_3 :
    b5bl_04bb_odBoxOk 19
      ⟨42, 43, 2, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_4 :
    b5bl_04bb_odBoxOk 19
      ⟨43, 44, 2, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_5 :
    b5bl_04bb_odBoxOk 19
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_6 :
    b5bl_04bb_odBoxOk 19
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_7 :
    b5bl_04bb_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_8 :
    b5bl_04bb_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_9 :
    b5bl_04bb_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_10 :
    b5bl_04bb_odBoxOk 19
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_11 :
    b5bl_04bb_odBoxOk 19
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_12 :
    b5bl_04bb_odBoxOk 19
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_13 :
    b5bl_04bb_odBoxOk 19
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_14 :
    b5bl_04bb_odBoxOk 19
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_15 :
    b5bl_04bb_odBoxOk 19
      ⟨27, 28, 1, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_16 :
    b5bl_04bb_odBoxOk 19
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_17 :
    b5bl_04bb_odBoxOk 19
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_18 :
    b5bl_04bb_odBoxOk 19
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_19 :
    b5bl_04bb_odBoxOk 19
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_20 :
    b5bl_04bb_odBoxOk 19
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_21 :
    b5bl_04bb_odBoxOk 19
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_22 :
    b5bl_04bb_odBoxOk 19
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_23 :
    b5bl_04bb_odBoxOk 19
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_24 :
    b5bl_04bb_odBoxOk 19
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_25 :
    b5bl_04bb_odBoxOk 19
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_26 :
    b5bl_04bb_odBoxOk 19
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_27 :
    b5bl_04bb_odBoxOk 19
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_28 :
    b5bl_04bb_odBoxOk 19
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_29 :
    b5bl_04bb_odBoxOk 19
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od19_30 :
    b5bl_04bb_odBoxOk 19
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_04bb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 19
      48 1 20 1 b5bl_04bb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od19_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_04bb_od20_0 :
    b5bl_04bb_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_1 :
    b5bl_04bb_odBoxOk 20
      ⟨85, 86, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_2 :
    b5bl_04bb_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_3 :
    b5bl_04bb_odBoxOk 20
      ⟨87, 89, 4, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_4 :
    b5bl_04bb_odBoxOk 20
      ⟨89, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_5 :
    b5bl_04bb_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_6 :
    b5bl_04bb_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_7 :
    b5bl_04bb_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_8 :
    b5bl_04bb_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_9 :
    b5bl_04bb_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_10 :
    b5bl_04bb_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_11 :
    b5bl_04bb_odBoxOk 20
      ⟨103, 107, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_12 :
    b5bl_04bb_odBoxOk 20
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_13 :
    b5bl_04bb_odBoxOk 20
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_14 :
    b5bl_04bb_odBoxOk 20
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_15 :
    b5bl_04bb_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_16 :
    b5bl_04bb_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_17 :
    b5bl_04bb_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_18 :
    b5bl_04bb_odBoxOk 20
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_19 :
    b5bl_04bb_odBoxOk 20
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_20 :
    b5bl_04bb_odBoxOk 20
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_21 :
    b5bl_04bb_odBoxOk 20
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_22 :
    b5bl_04bb_odBoxOk 20
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_23 :
    b5bl_04bb_odBoxOk 20
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_24 :
    b5bl_04bb_odBoxOk 20
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_25 :
    b5bl_04bb_odBoxOk 20
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_26 :
    b5bl_04bb_odBoxOk 20
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_27 :
    b5bl_04bb_odBoxOk 20
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_28 :
    b5bl_04bb_odBoxOk 20
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_29 :
    b5bl_04bb_odBoxOk 20
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_30 :
    b5bl_04bb_odBoxOk 20
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od20_31 :
    b5bl_04bb_odBoxOk 20
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_04bb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 20
      48 1 21 1 b5bl_04bb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od20_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_04bb_od21_0 :
    b5bl_04bb_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_1 :
    b5bl_04bb_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_2 :
    b5bl_04bb_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_3 :
    b5bl_04bb_odBoxOk 21
      ⟨46, 47, 2, 25, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_4 :
    b5bl_04bb_odBoxOk 21
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_5 :
    b5bl_04bb_odBoxOk 21
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_6 :
    b5bl_04bb_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_7 :
    b5bl_04bb_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_8 :
    b5bl_04bb_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_9 :
    b5bl_04bb_odBoxOk 21
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_10 :
    b5bl_04bb_odBoxOk 21
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_11 :
    b5bl_04bb_odBoxOk 21
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_12 :
    b5bl_04bb_odBoxOk 21
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_13 :
    b5bl_04bb_odBoxOk 21
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_14 :
    b5bl_04bb_odBoxOk 21
      ⟨57, 59, 2, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_15 :
    b5bl_04bb_odBoxOk 21
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_16 :
    b5bl_04bb_odBoxOk 21
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_17 :
    b5bl_04bb_odBoxOk 21
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_18 :
    b5bl_04bb_odBoxOk 21
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_19 :
    b5bl_04bb_odBoxOk 21
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_20 :
    b5bl_04bb_odBoxOk 21
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_21 :
    b5bl_04bb_odBoxOk 21
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_22 :
    b5bl_04bb_odBoxOk 21
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_23 :
    b5bl_04bb_odBoxOk 21
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_24 :
    b5bl_04bb_odBoxOk 21
      ⟨77, 81, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_25 :
    b5bl_04bb_odBoxOk 21
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_26 :
    b5bl_04bb_odBoxOk 21
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_27 :
    b5bl_04bb_odBoxOk 21
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od21_28 :
    b5bl_04bb_odBoxOk 21
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_04bb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 21
      48 1 22 1 b5bl_04bb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od21_28 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
