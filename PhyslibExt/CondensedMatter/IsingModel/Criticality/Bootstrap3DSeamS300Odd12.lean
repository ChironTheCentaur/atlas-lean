/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Odd Chunk 12 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..18]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_od15_0 :
    sms3_00_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_1 :
    sms3_00_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_2 :
    sms3_00_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_3 :
    sms3_00_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_4 :
    sms3_00_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_5 :
    sms3_00_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_6 :
    sms3_00_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_7 :
    sms3_00_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_8 :
    sms3_00_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_9 :
    sms3_00_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_10 :
    sms3_00_odBoxOk 15
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_11 :
    sms3_00_odBoxOk 15
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_12 :
    sms3_00_odBoxOk 15
      ⟨76, 77, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_13 :
    sms3_00_odBoxOk 15
      ⟨77, 79, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_14 :
    sms3_00_odBoxOk 15
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_15 :
    sms3_00_odBoxOk 15
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_16 :
    sms3_00_odBoxOk 15
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_17 :
    sms3_00_odBoxOk 15
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_18 :
    sms3_00_odBoxOk 15
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_19 :
    sms3_00_odBoxOk 15
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_20 :
    sms3_00_odBoxOk 15
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_21 :
    sms3_00_odBoxOk 15
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_22 :
    sms3_00_odBoxOk 15
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_23 :
    sms3_00_odBoxOk 15
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_24 :
    sms3_00_odBoxOk 15
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_25 :
    sms3_00_odBoxOk 15
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_26 :
    sms3_00_odBoxOk 15
      ⟨103, 107, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_27 :
    sms3_00_odBoxOk 15
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_28 :
    sms3_00_odBoxOk 15
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_29 :
    sms3_00_odBoxOk 15
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_30 :
    sms3_00_odBoxOk 15
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_31 :
    sms3_00_odBoxOk 15
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_32 :
    sms3_00_odBoxOk 15
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_33 :
    sms3_00_odBoxOk 15
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_34 :
    sms3_00_odBoxOk 15
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_35 :
    sms3_00_odBoxOk 15
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_36 :
    sms3_00_odBoxOk 15
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_37 :
    sms3_00_odBoxOk 15
      ⟨147, 155, 4, 12, 9, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_38 :
    sms3_00_odBoxOk 15
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_39 :
    sms3_00_odBoxOk 15
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_40 :
    sms3_00_odBoxOk 15
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_41 :
    sms3_00_odBoxOk 15
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od15_42 :
    sms3_00_odBoxOk 15
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 15
      48 1 16 1 sms3_00_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od15_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms3_00_od16_0 :
    sms3_00_odBoxOk 16
      ⟨68, 69, 4, 31, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_1 :
    sms3_00_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_2 :
    sms3_00_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_3 :
    sms3_00_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_4 :
    sms3_00_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_5 :
    sms3_00_odBoxOk 16
      ⟨73, 75, 4, 30, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_6 :
    sms3_00_odBoxOk 16
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_7 :
    sms3_00_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_8 :
    sms3_00_odBoxOk 16
      ⟨79, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_9 :
    sms3_00_odBoxOk 16
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_10 :
    sms3_00_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_11 :
    sms3_00_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_12 :
    sms3_00_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_13 :
    sms3_00_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_14 :
    sms3_00_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_15 :
    sms3_00_odBoxOk 16
      ⟨93, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_16 :
    sms3_00_odBoxOk 16
      ⟨97, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_17 :
    sms3_00_odBoxOk 16
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_18 :
    sms3_00_odBoxOk 16
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_19 :
    sms3_00_odBoxOk 16
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_20 :
    sms3_00_odBoxOk 16
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_21 :
    sms3_00_odBoxOk 16
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_22 :
    sms3_00_odBoxOk 16
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_23 :
    sms3_00_odBoxOk 16
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_24 :
    sms3_00_odBoxOk 16
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_25 :
    sms3_00_odBoxOk 16
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_26 :
    sms3_00_odBoxOk 16
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_27 :
    sms3_00_odBoxOk 16
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_28 :
    sms3_00_odBoxOk 16
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_29 :
    sms3_00_odBoxOk 16
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_30 :
    sms3_00_odBoxOk 16
      ⟨153, 161, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_31 :
    sms3_00_odBoxOk 16
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_32 :
    sms3_00_odBoxOk 16
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_33 :
    sms3_00_odBoxOk 16
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od16_34 :
    sms3_00_odBoxOk 16
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 16
      48 1 17 1 sms3_00_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od16_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms3_00_od17_0 :
    sms3_00_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_1 :
    sms3_00_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_2 :
    sms3_00_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_3 :
    sms3_00_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_4 :
    sms3_00_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_5 :
    sms3_00_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_6 :
    sms3_00_odBoxOk 17
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_7 :
    sms3_00_odBoxOk 17
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_8 :
    sms3_00_odBoxOk 17
      ⟨80, 81, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_9 :
    sms3_00_odBoxOk 17
      ⟨81, 82, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_10 :
    sms3_00_odBoxOk 17
      ⟨82, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_11 :
    sms3_00_odBoxOk 17
      ⟨83, 85, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_12 :
    sms3_00_odBoxOk 17
      ⟨85, 87, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_13 :
    sms3_00_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_14 :
    sms3_00_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_15 :
    sms3_00_odBoxOk 17
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_16 :
    sms3_00_odBoxOk 17
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_17 :
    sms3_00_odBoxOk 17
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_18 :
    sms3_00_odBoxOk 17
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_19 :
    sms3_00_odBoxOk 17
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_20 :
    sms3_00_odBoxOk 17
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_21 :
    sms3_00_odBoxOk 17
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_22 :
    sms3_00_odBoxOk 17
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_23 :
    sms3_00_odBoxOk 17
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_24 :
    sms3_00_odBoxOk 17
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_25 :
    sms3_00_odBoxOk 17
      ⟨113, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_26 :
    sms3_00_odBoxOk 17
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_27 :
    sms3_00_odBoxOk 17
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_28 :
    sms3_00_odBoxOk 17
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_29 :
    sms3_00_odBoxOk 17
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_30 :
    sms3_00_odBoxOk 17
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_31 :
    sms3_00_odBoxOk 17
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_32 :
    sms3_00_odBoxOk 17
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_33 :
    sms3_00_odBoxOk 17
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_34 :
    sms3_00_odBoxOk 17
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_35 :
    sms3_00_odBoxOk 17
      ⟨153, 161, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_36 :
    sms3_00_odBoxOk 17
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_37 :
    sms3_00_odBoxOk 17
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_38 :
    sms3_00_odBoxOk 17
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od17_39 :
    sms3_00_odBoxOk 17
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 17
      48 1 18 1 sms3_00_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od17_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms3_00_od18_0 :
    sms3_00_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_1 :
    sms3_00_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_2 :
    sms3_00_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_3 :
    sms3_00_odBoxOk 18
      ⟨79, 81, 4, 29, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_4 :
    sms3_00_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_5 :
    sms3_00_odBoxOk 18
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_6 :
    sms3_00_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_7 :
    sms3_00_odBoxOk 18
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_8 :
    sms3_00_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_9 :
    sms3_00_odBoxOk 18
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_10 :
    sms3_00_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_11 :
    sms3_00_odBoxOk 18
      ⟨95, 99, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_12 :
    sms3_00_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_13 :
    sms3_00_odBoxOk 18
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_14 :
    sms3_00_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_15 :
    sms3_00_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_16 :
    sms3_00_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_17 :
    sms3_00_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_18 :
    sms3_00_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_19 :
    sms3_00_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_20 :
    sms3_00_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_21 :
    sms3_00_odBoxOk 18
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_22 :
    sms3_00_odBoxOk 18
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_23 :
    sms3_00_odBoxOk 18
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_24 :
    sms3_00_odBoxOk 18
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_25 :
    sms3_00_odBoxOk 18
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_26 :
    sms3_00_odBoxOk 18
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_27 :
    sms3_00_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_28 :
    sms3_00_odBoxOk 18
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od18_29 :
    sms3_00_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 18
      48 1 19 1 sms3_00_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od18_29 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
