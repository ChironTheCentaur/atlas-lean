/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Odd Chunk 13 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [19..24]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_od19_0 :
    sms3_00_odBoxOk 19
      ⟨80, 81, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_1 :
    sms3_00_odBoxOk 19
      ⟨81, 82, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_2 :
    sms3_00_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_3 :
    sms3_00_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_4 :
    sms3_00_odBoxOk 19
      ⟨84, 85, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_5 :
    sms3_00_odBoxOk 19
      ⟨85, 86, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_6 :
    sms3_00_odBoxOk 19
      ⟨43, 44, 2, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_7 :
    sms3_00_odBoxOk 19
      ⟨44, 45, 2, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_8 :
    sms3_00_odBoxOk 19
      ⟨45, 46, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_9 :
    sms3_00_odBoxOk 19
      ⟨46, 47, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_10 :
    sms3_00_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_11 :
    sms3_00_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_12 :
    sms3_00_odBoxOk 19
      ⟨49, 50, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_13 :
    sms3_00_odBoxOk 19
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_14 :
    sms3_00_odBoxOk 19
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_15 :
    sms3_00_odBoxOk 19
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_16 :
    sms3_00_odBoxOk 19
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_17 :
    sms3_00_odBoxOk 19
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_18 :
    sms3_00_odBoxOk 19
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_19 :
    sms3_00_odBoxOk 19
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_20 :
    sms3_00_odBoxOk 19
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_21 :
    sms3_00_odBoxOk 19
      ⟨29, 30, 1, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_22 :
    sms3_00_odBoxOk 19
      ⟨30, 31, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_23 :
    sms3_00_odBoxOk 19
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_24 :
    sms3_00_odBoxOk 19
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_25 :
    sms3_00_odBoxOk 19
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_26 :
    sms3_00_odBoxOk 19
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_27 :
    sms3_00_odBoxOk 19
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_28 :
    sms3_00_odBoxOk 19
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_29 :
    sms3_00_odBoxOk 19
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_30 :
    sms3_00_odBoxOk 19
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_31 :
    sms3_00_odBoxOk 19
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_32 :
    sms3_00_odBoxOk 19
      ⟨40, 42, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_33 :
    sms3_00_odBoxOk 19
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_34 :
    sms3_00_odBoxOk 19
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od19_35 :
    sms3_00_odBoxOk 19
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 19
      48 1 20 1 sms3_00_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od19_35 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms3_00_od20_0 :
    sms3_00_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_1 :
    sms3_00_odBoxOk 20
      ⟨85, 87, 4, 27, 9, 4, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_2 :
    sms3_00_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_3 :
    sms3_00_odBoxOk 20
      ⟨89, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_4 :
    sms3_00_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_5 :
    sms3_00_odBoxOk 20
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_6 :
    sms3_00_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_7 :
    sms3_00_odBoxOk 20
      ⟨97, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_8 :
    sms3_00_odBoxOk 20
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_9 :
    sms3_00_odBoxOk 20
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_10 :
    sms3_00_odBoxOk 20
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_11 :
    sms3_00_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_12 :
    sms3_00_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_13 :
    sms3_00_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_14 :
    sms3_00_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_15 :
    sms3_00_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_16 :
    sms3_00_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_17 :
    sms3_00_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_18 :
    sms3_00_odBoxOk 20
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_19 :
    sms3_00_odBoxOk 20
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_20 :
    sms3_00_odBoxOk 20
      ⟨149, 157, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_21 :
    sms3_00_odBoxOk 20
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_22 :
    sms3_00_odBoxOk 20
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_23 :
    sms3_00_odBoxOk 20
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_24 :
    sms3_00_odBoxOk 20
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od20_25 :
    sms3_00_odBoxOk 20
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 20
      48 1 21 1 sms3_00_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od20_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms3_00_od21_0 :
    sms3_00_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_1 :
    sms3_00_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_2 :
    sms3_00_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_3 :
    sms3_00_odBoxOk 21
      ⟨46, 47, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_4 :
    sms3_00_odBoxOk 21
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_5 :
    sms3_00_odBoxOk 21
      ⟨48, 49, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_6 :
    sms3_00_odBoxOk 21
      ⟨49, 50, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_7 :
    sms3_00_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_8 :
    sms3_00_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_9 :
    sms3_00_odBoxOk 21
      ⟨52, 53, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_10 :
    sms3_00_odBoxOk 21
      ⟨53, 54, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_11 :
    sms3_00_odBoxOk 21
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_12 :
    sms3_00_odBoxOk 21
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_13 :
    sms3_00_odBoxOk 21
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_14 :
    sms3_00_odBoxOk 21
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_15 :
    sms3_00_odBoxOk 21
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_16 :
    sms3_00_odBoxOk 21
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_17 :
    sms3_00_odBoxOk 21
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_18 :
    sms3_00_odBoxOk 21
      ⟨61, 63, 2, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_19 :
    sms3_00_odBoxOk 21
      ⟨63, 65, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_20 :
    sms3_00_odBoxOk 21
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_21 :
    sms3_00_odBoxOk 21
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_22 :
    sms3_00_odBoxOk 21
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_23 :
    sms3_00_odBoxOk 21
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_24 :
    sms3_00_odBoxOk 21
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_25 :
    sms3_00_odBoxOk 21
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_26 :
    sms3_00_odBoxOk 21
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_27 :
    sms3_00_odBoxOk 21
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_28 :
    sms3_00_odBoxOk 21
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_29 :
    sms3_00_odBoxOk 21
      ⟨83, 87, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_30 :
    sms3_00_odBoxOk 21
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_31 :
    sms3_00_odBoxOk 21
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od21_32 :
    sms3_00_odBoxOk 21
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 21
      48 1 22 1 sms3_00_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od21_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms3_00_od22_0 :
    sms3_00_odBoxOk 22
      ⟨46, 47, 2, 25, 9, 4, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_1 :
    sms3_00_odBoxOk 22
      ⟨47, 48, 2, 25, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_2 :
    sms3_00_odBoxOk 22
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_3 :
    sms3_00_odBoxOk 22
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_4 :
    sms3_00_odBoxOk 22
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_5 :
    sms3_00_odBoxOk 22
      ⟨51, 53, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_6 :
    sms3_00_odBoxOk 22
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_7 :
    sms3_00_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_8 :
    sms3_00_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_9 :
    sms3_00_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_10 :
    sms3_00_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_11 :
    sms3_00_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_12 :
    sms3_00_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_13 :
    sms3_00_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_14 :
    sms3_00_odBoxOk 22
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_15 :
    sms3_00_odBoxOk 22
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_16 :
    sms3_00_odBoxOk 22
      ⟨73, 77, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_17 :
    sms3_00_odBoxOk 22
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_18 :
    sms3_00_odBoxOk 22
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_19 :
    sms3_00_odBoxOk 22
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_20 :
    sms3_00_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od22_21 :
    sms3_00_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 22
      48 1 23 1 sms3_00_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od22_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms3_00_od23_0 :
    sms3_00_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_1 :
    sms3_00_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_2 :
    sms3_00_odBoxOk 23
      ⟨99, 101, 4, 24, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_3 :
    sms3_00_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_4 :
    sms3_00_odBoxOk 23
      ⟨103, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_5 :
    sms3_00_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_6 :
    sms3_00_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_7 :
    sms3_00_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_8 :
    sms3_00_odBoxOk 23
      ⟨111, 113, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_9 :
    sms3_00_odBoxOk 23
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_10 :
    sms3_00_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_11 :
    sms3_00_odBoxOk 23
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_12 :
    sms3_00_odBoxOk 23
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_13 :
    sms3_00_odBoxOk 23
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_14 :
    sms3_00_odBoxOk 23
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_15 :
    sms3_00_odBoxOk 23
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_16 :
    sms3_00_odBoxOk 23
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_17 :
    sms3_00_odBoxOk 23
      ⟨129, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_18 :
    sms3_00_odBoxOk 23
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_19 :
    sms3_00_odBoxOk 23
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_20 :
    sms3_00_odBoxOk 23
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_21 :
    sms3_00_odBoxOk 23
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_22 :
    sms3_00_odBoxOk 23
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_23 :
    sms3_00_odBoxOk 23
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_24 :
    sms3_00_odBoxOk 23
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_25 :
    sms3_00_odBoxOk 23
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_26 :
    sms3_00_odBoxOk 23
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_27 :
    sms3_00_odBoxOk 23
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_28 :
    sms3_00_odBoxOk 23
      ⟨173, 181, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_29 :
    sms3_00_odBoxOk 23
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od23_30 :
    sms3_00_odBoxOk 23
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 23
      48 1 24 1 sms3_00_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od23_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms3_00_od24_0 :
    sms3_00_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 4, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_1 :
    sms3_00_odBoxOk 24
      ⟨51, 52, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_2 :
    sms3_00_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_3 :
    sms3_00_odBoxOk 24
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_4 :
    sms3_00_odBoxOk 24
      ⟨27, 28, 1, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_5 :
    sms3_00_odBoxOk 24
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_6 :
    sms3_00_odBoxOk 24
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_7 :
    sms3_00_odBoxOk 24
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_8 :
    sms3_00_odBoxOk 24
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_9 :
    sms3_00_odBoxOk 24
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_10 :
    sms3_00_odBoxOk 24
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_11 :
    sms3_00_odBoxOk 24
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_12 :
    sms3_00_odBoxOk 24
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_13 :
    sms3_00_odBoxOk 24
      ⟨36, 38, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_14 :
    sms3_00_odBoxOk 24
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_15 :
    sms3_00_odBoxOk 24
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_16 :
    sms3_00_odBoxOk 24
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_17 :
    sms3_00_odBoxOk 24
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od24_18 :
    sms3_00_odBoxOk 24
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 24
      48 1 25 1 sms3_00_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od24_18 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
