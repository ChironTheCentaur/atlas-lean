/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Odd Chunk 11 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..14]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_od12_0 :
    sms3_00_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_1 :
    sms3_00_odBoxOk 12
      ⟨105, 106, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_2 :
    sms3_00_odBoxOk 12
      ⟨106, 107, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_3 :
    sms3_00_odBoxOk 12
      ⟨107, 108, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_4 :
    sms3_00_odBoxOk 12
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_5 :
    sms3_00_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_6 :
    sms3_00_odBoxOk 12
      ⟨55, 56, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_7 :
    sms3_00_odBoxOk 12
      ⟨56, 57, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_8 :
    sms3_00_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_9 :
    sms3_00_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_10 :
    sms3_00_odBoxOk 12
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_11 :
    sms3_00_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_12 :
    sms3_00_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_13 :
    sms3_00_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_14 :
    sms3_00_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_15 :
    sms3_00_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_16 :
    sms3_00_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_17 :
    sms3_00_odBoxOk 12
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_18 :
    sms3_00_odBoxOk 12
      ⟨67, 69, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_19 :
    sms3_00_odBoxOk 12
      ⟨69, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_20 :
    sms3_00_odBoxOk 12
      ⟨71, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_21 :
    sms3_00_odBoxOk 12
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_22 :
    sms3_00_odBoxOk 12
      ⟨75, 77, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_23 :
    sms3_00_odBoxOk 12
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_24 :
    sms3_00_odBoxOk 12
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_25 :
    sms3_00_odBoxOk 12
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_26 :
    sms3_00_odBoxOk 12
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_27 :
    sms3_00_odBoxOk 12
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_28 :
    sms3_00_odBoxOk 12
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_29 :
    sms3_00_odBoxOk 12
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_30 :
    sms3_00_odBoxOk 12
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_31 :
    sms3_00_odBoxOk 12
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_32 :
    sms3_00_odBoxOk 12
      ⟨95, 99, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_33 :
    sms3_00_odBoxOk 12
      ⟨99, 103, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_34 :
    sms3_00_odBoxOk 12
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_35 :
    sms3_00_odBoxOk 12
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_36 :
    sms3_00_odBoxOk 12
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_37 :
    sms3_00_odBoxOk 12
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_38 :
    sms3_00_odBoxOk 12
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_39 :
    sms3_00_odBoxOk 12
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_40 :
    sms3_00_odBoxOk 12
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_41 :
    sms3_00_odBoxOk 12
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_42 :
    sms3_00_odBoxOk 12
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_43 :
    sms3_00_odBoxOk 12
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_44 :
    sms3_00_odBoxOk 12
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_45 :
    sms3_00_odBoxOk 12
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_46 :
    sms3_00_odBoxOk 12
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_47 :
    sms3_00_odBoxOk 12
      ⟨155, 163, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_48 :
    sms3_00_odBoxOk 12
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_49 :
    sms3_00_odBoxOk 12
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_50 :
    sms3_00_odBoxOk 12
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od12_51 :
    sms3_00_odBoxOk 12
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 12
      48 1 13 1 sms3_00_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od12_51 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms3_00_od13_0 :
    sms3_00_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_1 :
    sms3_00_odBoxOk 13
      ⟨57, 58, 4, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_2 :
    sms3_00_odBoxOk 13
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_3 :
    sms3_00_odBoxOk 13
      ⟨117, 119, 8, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_4 :
    sms3_00_odBoxOk 13
      ⟨119, 121, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_5 :
    sms3_00_odBoxOk 13
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_6 :
    sms3_00_odBoxOk 13
      ⟨123, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_7 :
    sms3_00_odBoxOk 13
      ⟨125, 127, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_8 :
    sms3_00_odBoxOk 13
      ⟨127, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_9 :
    sms3_00_odBoxOk 13
      ⟨129, 131, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_10 :
    sms3_00_odBoxOk 13
      ⟨131, 133, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_11 :
    sms3_00_odBoxOk 13
      ⟨133, 135, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_12 :
    sms3_00_odBoxOk 13
      ⟨135, 137, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_13 :
    sms3_00_odBoxOk 13
      ⟨137, 139, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_14 :
    sms3_00_odBoxOk 13
      ⟨139, 141, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_15 :
    sms3_00_odBoxOk 13
      ⟨141, 143, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_16 :
    sms3_00_odBoxOk 13
      ⟨143, 147, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_17 :
    sms3_00_odBoxOk 13
      ⟨147, 151, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_18 :
    sms3_00_odBoxOk 13
      ⟨151, 155, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_19 :
    sms3_00_odBoxOk 13
      ⟨155, 159, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_20 :
    sms3_00_odBoxOk 13
      ⟨159, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_21 :
    sms3_00_odBoxOk 13
      ⟨163, 167, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_22 :
    sms3_00_odBoxOk 13
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_23 :
    sms3_00_odBoxOk 13
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_24 :
    sms3_00_odBoxOk 13
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_25 :
    sms3_00_odBoxOk 13
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_26 :
    sms3_00_odBoxOk 13
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_27 :
    sms3_00_odBoxOk 13
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_28 :
    sms3_00_odBoxOk 13
      ⟨191, 199, 8, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_29 :
    sms3_00_odBoxOk 13
      ⟨199, 207, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_30 :
    sms3_00_odBoxOk 13
      ⟨207, 215, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_31 :
    sms3_00_odBoxOk 13
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_32 :
    sms3_00_odBoxOk 13
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_33 :
    sms3_00_odBoxOk 13
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_34 :
    sms3_00_odBoxOk 13
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_35 :
    sms3_00_odBoxOk 13
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_36 :
    sms3_00_odBoxOk 13
      ⟨255, 263, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_37 :
    sms3_00_odBoxOk 13
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_38 :
    sms3_00_odBoxOk 13
      ⟨271, 279, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_39 :
    sms3_00_odBoxOk 13
      ⟨279, 287, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_40 :
    sms3_00_odBoxOk 13
      ⟨287, 303, 8, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_41 :
    sms3_00_odBoxOk 13
      ⟨303, 319, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_42 :
    sms3_00_odBoxOk 13
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_43 :
    sms3_00_odBoxOk 13
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_44 :
    sms3_00_odBoxOk 13
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od13_45 :
    sms3_00_odBoxOk 13
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 13
      48 1 14 1 sms3_00_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od13_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms3_00_od14_0 :
    sms3_00_odBoxOk 14
      ⟨60, 61, 4, 33, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_1 :
    sms3_00_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_2 :
    sms3_00_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_3 :
    sms3_00_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_4 :
    sms3_00_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_5 :
    sms3_00_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_6 :
    sms3_00_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_7 :
    sms3_00_odBoxOk 14
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_8 :
    sms3_00_odBoxOk 14
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_9 :
    sms3_00_odBoxOk 14
      ⟨69, 71, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_10 :
    sms3_00_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_11 :
    sms3_00_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_12 :
    sms3_00_odBoxOk 14
      ⟨75, 77, 4, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_13 :
    sms3_00_odBoxOk 14
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_14 :
    sms3_00_odBoxOk 14
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_15 :
    sms3_00_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_16 :
    sms3_00_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_17 :
    sms3_00_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_18 :
    sms3_00_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_19 :
    sms3_00_odBoxOk 14
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_20 :
    sms3_00_odBoxOk 14
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_21 :
    sms3_00_odBoxOk 14
      ⟨93, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_22 :
    sms3_00_odBoxOk 14
      ⟨97, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_23 :
    sms3_00_odBoxOk 14
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_24 :
    sms3_00_odBoxOk 14
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_25 :
    sms3_00_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_26 :
    sms3_00_odBoxOk 14
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_27 :
    sms3_00_odBoxOk 14
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_28 :
    sms3_00_odBoxOk 14
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_29 :
    sms3_00_odBoxOk 14
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_30 :
    sms3_00_odBoxOk 14
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_31 :
    sms3_00_odBoxOk 14
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_32 :
    sms3_00_odBoxOk 14
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_33 :
    sms3_00_odBoxOk 14
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_34 :
    sms3_00_odBoxOk 14
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_35 :
    sms3_00_odBoxOk 14
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_36 :
    sms3_00_odBoxOk 14
      ⟨153, 161, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_37 :
    sms3_00_odBoxOk 14
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_38 :
    sms3_00_odBoxOk 14
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_39 :
    sms3_00_odBoxOk 14
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od14_40 :
    sms3_00_odBoxOk 14
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 14
      48 1 15 1 sms3_00_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od14_40 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
