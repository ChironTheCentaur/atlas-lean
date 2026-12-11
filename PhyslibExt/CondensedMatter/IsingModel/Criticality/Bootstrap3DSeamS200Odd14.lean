/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Odd Chunk 14 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [25..42]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_od25_0 :
    sms2_00_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_1 :
    sms2_00_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_2 :
    sms2_00_odBoxOk 25
      ⟨107, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_3 :
    sms2_00_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_4 :
    sms2_00_odBoxOk 25
      ⟨111, 113, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_5 :
    sms2_00_odBoxOk 25
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_6 :
    sms2_00_odBoxOk 25
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_7 :
    sms2_00_odBoxOk 25
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_8 :
    sms2_00_odBoxOk 25
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_9 :
    sms2_00_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_10 :
    sms2_00_odBoxOk 25
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_11 :
    sms2_00_odBoxOk 25
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_12 :
    sms2_00_odBoxOk 25
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_13 :
    sms2_00_odBoxOk 25
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_14 :
    sms2_00_odBoxOk 25
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_15 :
    sms2_00_odBoxOk 25
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_16 :
    sms2_00_odBoxOk 25
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_17 :
    sms2_00_odBoxOk 25
      ⟨139, 143, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_18 :
    sms2_00_odBoxOk 25
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_19 :
    sms2_00_odBoxOk 25
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_20 :
    sms2_00_odBoxOk 25
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_21 :
    sms2_00_odBoxOk 25
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_22 :
    sms2_00_odBoxOk 25
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_23 :
    sms2_00_odBoxOk 25
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_24 :
    sms2_00_odBoxOk 25
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_25 :
    sms2_00_odBoxOk 25
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_26 :
    sms2_00_odBoxOk 25
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_27 :
    sms2_00_odBoxOk 25
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_28 :
    sms2_00_odBoxOk 25
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od25_29 :
    sms2_00_odBoxOk 25
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 25
      48 1 26 1 sms2_00_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od25_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od26_0 :
    sms2_00_odBoxOk 26
      ⟨54, 55, 2, 21, 8, 3, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_1 :
    sms2_00_odBoxOk 26
      ⟨55, 56, 2, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_2 :
    sms2_00_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_3 :
    sms2_00_odBoxOk 26
      ⟨57, 59, 2, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_4 :
    sms2_00_odBoxOk 26
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_5 :
    sms2_00_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_6 :
    sms2_00_odBoxOk 26
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_7 :
    sms2_00_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_8 :
    sms2_00_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_9 :
    sms2_00_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_10 :
    sms2_00_odBoxOk 26
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_11 :
    sms2_00_odBoxOk 26
      ⟨73, 77, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_12 :
    sms2_00_odBoxOk 26
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_13 :
    sms2_00_odBoxOk 26
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_14 :
    sms2_00_odBoxOk 26
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_15 :
    sms2_00_odBoxOk 26
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od26_16 :
    sms2_00_odBoxOk 26
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 26
      48 1 27 1 sms2_00_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od26_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od27_0 :
    sms2_00_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_1 :
    sms2_00_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_2 :
    sms2_00_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_3 :
    sms2_00_odBoxOk 27
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_4 :
    sms2_00_odBoxOk 27
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_5 :
    sms2_00_odBoxOk 27
      ⟨121, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_6 :
    sms2_00_odBoxOk 27
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_7 :
    sms2_00_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_8 :
    sms2_00_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_9 :
    sms2_00_odBoxOk 27
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_10 :
    sms2_00_odBoxOk 27
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_11 :
    sms2_00_odBoxOk 27
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_12 :
    sms2_00_odBoxOk 27
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_13 :
    sms2_00_odBoxOk 27
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_14 :
    sms2_00_odBoxOk 27
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_15 :
    sms2_00_odBoxOk 27
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_16 :
    sms2_00_odBoxOk 27
      ⟨143, 147, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_17 :
    sms2_00_odBoxOk 27
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_18 :
    sms2_00_odBoxOk 27
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_19 :
    sms2_00_odBoxOk 27
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_20 :
    sms2_00_odBoxOk 27
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_21 :
    sms2_00_odBoxOk 27
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_22 :
    sms2_00_odBoxOk 27
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_23 :
    sms2_00_odBoxOk 27
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_24 :
    sms2_00_odBoxOk 27
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_25 :
    sms2_00_odBoxOk 27
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_26 :
    sms2_00_odBoxOk 27
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od27_27 :
    sms2_00_odBoxOk 27
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 27
      48 1 28 1 sms2_00_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od27_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od28_0 :
    sms2_00_odBoxOk 28
      ⟨58, 59, 2, 19, 8, 3, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_1 :
    sms2_00_odBoxOk 28
      ⟨59, 60, 2, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_2 :
    sms2_00_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_3 :
    sms2_00_odBoxOk 28
      ⟨61, 63, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_4 :
    sms2_00_odBoxOk 28
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_5 :
    sms2_00_odBoxOk 28
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_6 :
    sms2_00_odBoxOk 28
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_7 :
    sms2_00_odBoxOk 28
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_8 :
    sms2_00_odBoxOk 28
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_9 :
    sms2_00_odBoxOk 28
      ⟨73, 77, 2, 12, 9, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_10 :
    sms2_00_odBoxOk 28
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_11 :
    sms2_00_odBoxOk 28
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_12 :
    sms2_00_odBoxOk 28
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_13 :
    sms2_00_odBoxOk 28
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od28_14 :
    sms2_00_odBoxOk 28
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 28
      48 1 29 1 sms2_00_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od28_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od29_0 :
    sms2_00_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_1 :
    sms2_00_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_2 :
    sms2_00_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_3 :
    sms2_00_odBoxOk 29
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_4 :
    sms2_00_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_5 :
    sms2_00_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_6 :
    sms2_00_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_7 :
    sms2_00_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_8 :
    sms2_00_odBoxOk 29
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_9 :
    sms2_00_odBoxOk 29
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_10 :
    sms2_00_odBoxOk 29
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_11 :
    sms2_00_odBoxOk 29
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_12 :
    sms2_00_odBoxOk 29
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_13 :
    sms2_00_odBoxOk 29
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_14 :
    sms2_00_odBoxOk 29
      ⟨147, 151, 4, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_15 :
    sms2_00_odBoxOk 29
      ⟨151, 155, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_16 :
    sms2_00_odBoxOk 29
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_17 :
    sms2_00_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_18 :
    sms2_00_odBoxOk 29
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_19 :
    sms2_00_odBoxOk 29
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_20 :
    sms2_00_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_21 :
    sms2_00_odBoxOk 29
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_22 :
    sms2_00_odBoxOk 29
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_23 :
    sms2_00_odBoxOk 29
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od29_24 :
    sms2_00_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 29
      48 1 30 1 sms2_00_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od29_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od30_0 :
    sms2_00_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 3, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od30_1 :
    sms2_00_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od30_2 :
    sms2_00_odBoxOk 30
      ⟨32, 33, 1, 16, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od30_3 :
    sms2_00_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od30_4 :
    sms2_00_odBoxOk 30
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od30_5 :
    sms2_00_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od30_6 :
    sms2_00_odBoxOk 30
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od30_7 :
    sms2_00_odBoxOk 30
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od30_8 :
    sms2_00_odBoxOk 30
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od30_9 :
    sms2_00_odBoxOk 30
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od30_10 :
    sms2_00_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od30_11 :
    sms2_00_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od30_12 :
    sms2_00_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 30
      48 1 31 1 sms2_00_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od30_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od31_0 :
    sms2_00_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_1 :
    sms2_00_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_2 :
    sms2_00_odBoxOk 31
      ⟨131, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_3 :
    sms2_00_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_4 :
    sms2_00_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_5 :
    sms2_00_odBoxOk 31
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_6 :
    sms2_00_odBoxOk 31
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_7 :
    sms2_00_odBoxOk 31
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_8 :
    sms2_00_odBoxOk 31
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_9 :
    sms2_00_odBoxOk 31
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_10 :
    sms2_00_odBoxOk 31
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_11 :
    sms2_00_odBoxOk 31
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_12 :
    sms2_00_odBoxOk 31
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_13 :
    sms2_00_odBoxOk 31
      ⟨153, 157, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_14 :
    sms2_00_odBoxOk 31
      ⟨157, 161, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_15 :
    sms2_00_odBoxOk 31
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_16 :
    sms2_00_odBoxOk 31
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_17 :
    sms2_00_odBoxOk 31
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_18 :
    sms2_00_odBoxOk 31
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_19 :
    sms2_00_odBoxOk 31
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_20 :
    sms2_00_odBoxOk 31
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_21 :
    sms2_00_odBoxOk 31
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od31_22 :
    sms2_00_odBoxOk 31
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 31
      48 1 32 1 sms2_00_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od31_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od32_0 :
    sms2_00_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od32_1 :
    sms2_00_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od32_2 :
    sms2_00_odBoxOk 32
      ⟨34, 35, 1, 14, 9, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od32_3 :
    sms2_00_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od32_4 :
    sms2_00_odBoxOk 32
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od32_5 :
    sms2_00_odBoxOk 32
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od32_6 :
    sms2_00_odBoxOk 32
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od32_7 :
    sms2_00_odBoxOk 32
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od32_8 :
    sms2_00_odBoxOk 32
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od32_9 :
    sms2_00_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od32_10 :
    sms2_00_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od32_11 :
    sms2_00_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 32
      48 1 33 1 sms2_00_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od32_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od33_0 :
    sms2_00_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_1 :
    sms2_00_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_2 :
    sms2_00_odBoxOk 33
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_3 :
    sms2_00_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_4 :
    sms2_00_odBoxOk 33
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_5 :
    sms2_00_odBoxOk 33
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_6 :
    sms2_00_odBoxOk 33
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_7 :
    sms2_00_odBoxOk 33
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_8 :
    sms2_00_odBoxOk 33
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_9 :
    sms2_00_odBoxOk 33
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_10 :
    sms2_00_odBoxOk 33
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_11 :
    sms2_00_odBoxOk 33
      ⟨157, 161, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_12 :
    sms2_00_odBoxOk 33
      ⟨161, 165, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_13 :
    sms2_00_odBoxOk 33
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_14 :
    sms2_00_odBoxOk 33
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_15 :
    sms2_00_odBoxOk 33
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_16 :
    sms2_00_odBoxOk 33
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_17 :
    sms2_00_odBoxOk 33
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_18 :
    sms2_00_odBoxOk 33
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od33_19 :
    sms2_00_odBoxOk 33
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 33
      48 1 34 1 sms2_00_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od33_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od34_0 :
    sms2_00_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 3, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od34_1 :
    sms2_00_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od34_2 :
    sms2_00_odBoxOk 34
      ⟨36, 37, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od34_3 :
    sms2_00_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od34_4 :
    sms2_00_odBoxOk 34
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od34_5 :
    sms2_00_odBoxOk 34
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od34_6 :
    sms2_00_odBoxOk 34
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od34_7 :
    sms2_00_odBoxOk 34
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od34_8 :
    sms2_00_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od34_9 :
    sms2_00_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 34
      48 1 35 1 sms2_00_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od34_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od35_0 :
    sms2_00_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_1 :
    sms2_00_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_2 :
    sms2_00_odBoxOk 35
      ⟨147, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_3 :
    sms2_00_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_4 :
    sms2_00_odBoxOk 35
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_5 :
    sms2_00_odBoxOk 35
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_6 :
    sms2_00_odBoxOk 35
      ⟨155, 159, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_7 :
    sms2_00_odBoxOk 35
      ⟨159, 163, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_8 :
    sms2_00_odBoxOk 35
      ⟨163, 167, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_9 :
    sms2_00_odBoxOk 35
      ⟨167, 171, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_10 :
    sms2_00_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_11 :
    sms2_00_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_12 :
    sms2_00_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_13 :
    sms2_00_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od35_14 :
    sms2_00_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 35
      48 1 36 1 sms2_00_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od35_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od36_0 :
    sms2_00_odBoxOk 36
      ⟨74, 75, 2, 11, 8, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od36_1 :
    sms2_00_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od36_2 :
    sms2_00_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od36_3 :
    sms2_00_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od36_4 :
    sms2_00_odBoxOk 36
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od36_5 :
    sms2_00_odBoxOk 36
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od36_6 :
    sms2_00_odBoxOk 36
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od36_7 :
    sms2_00_odBoxOk 36
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od36_8 :
    sms2_00_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 36
      48 1 37 1 sms2_00_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od36_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od37_0 :
    sms2_00_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od37_1 :
    sms2_00_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od37_2 :
    sms2_00_odBoxOk 37
      ⟨155, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od37_3 :
    sms2_00_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od37_4 :
    sms2_00_odBoxOk 37
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od37_5 :
    sms2_00_odBoxOk 37
      ⟨161, 165, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od37_6 :
    sms2_00_odBoxOk 37
      ⟨165, 169, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od37_7 :
    sms2_00_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od37_8 :
    sms2_00_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od37_9 :
    sms2_00_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od37_10 :
    sms2_00_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od37_11 :
    sms2_00_odBoxOk 37
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od37_12 :
    sms2_00_odBoxOk 37
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 37
      48 1 38 1 sms2_00_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od37_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od38_0 :
    sms2_00_odBoxOk 38
      ⟨78, 79, 2, 9, 8, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od38_1 :
    sms2_00_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od38_2 :
    sms2_00_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od38_3 :
    sms2_00_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od38_4 :
    sms2_00_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od38_5 :
    sms2_00_odBoxOk 38
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od38_6 :
    sms2_00_odBoxOk 38
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od38_7 :
    sms2_00_odBoxOk 38
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 38
      48 1 39 1 sms2_00_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od38_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od39_0 :
    sms2_00_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od39_1 :
    sms2_00_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od39_2 :
    sms2_00_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od39_3 :
    sms2_00_odBoxOk 39
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od39_4 :
    sms2_00_odBoxOk 39
      ⟨167, 171, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od39_5 :
    sms2_00_odBoxOk 39
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od39_6 :
    sms2_00_odBoxOk 39
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od39_7 :
    sms2_00_odBoxOk 39
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od39_8 :
    sms2_00_odBoxOk 39
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od39_9 :
    sms2_00_odBoxOk 39
      ⟨374, 379, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od39_10 :
    sms2_00_odBoxOk 39
      ⟨379, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 39
      48 1 40 1 sms2_00_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od39_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od39_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od40_0 :
    sms2_00_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od40_1 :
    sms2_00_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od40_2 :
    sms2_00_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od40_3 :
    sms2_00_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od40_4 :
    sms2_00_odBoxOk 40
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od40_5 :
    sms2_00_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 40
      48 1 41 1 sms2_00_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od40_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od41_0 :
    sms2_00_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od41_1 :
    sms2_00_odBoxOk 41
      ⟨170, 171, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od41_2 :
    sms2_00_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od41_3 :
    sms2_00_odBoxOk 41
      ⟨173, 175, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od41_4 :
    sms2_00_odBoxOk 41
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od41_5 :
    sms2_00_odBoxOk 41
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od41_6 :
    sms2_00_odBoxOk 41
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od41_7 :
    sms2_00_odBoxOk 41
      ⟨374, 379, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od41_8 :
    sms2_00_odBoxOk 41
      ⟨379, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 41
      48 1 42 1 sms2_00_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od41_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od41_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od42_0 :
    sms2_00_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od42_1 :
    sms2_00_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od42_2 :
    sms2_00_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od42_3 :
    sms2_00_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od42_4 :
    sms2_00_odBoxOk 42
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 42
      48 1 43 1 sms2_00_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
