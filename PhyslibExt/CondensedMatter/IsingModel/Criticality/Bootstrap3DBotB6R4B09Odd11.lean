/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B09Core

/-!
# Mixed Odd Chunk 11 for `[0.51805,0.5184]x[1.3994,1.3996]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..22]` for `b6r4b_09` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_09_od13_0 :
    b6r4b_09_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_1 :
    b6r4b_09_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_2 :
    b6r4b_09_odBoxOk 13
      ⟨58, 59, 4, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_3 :
    b6r4b_09_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_4 :
    b6r4b_09_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_5 :
    b6r4b_09_odBoxOk 13
      ⟨61, 62, 4, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_6 :
    b6r4b_09_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_7 :
    b6r4b_09_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_8 :
    b6r4b_09_odBoxOk 13
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_9 :
    b6r4b_09_odBoxOk 13
      ⟨65, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_10 :
    b6r4b_09_odBoxOk 13
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_11 :
    b6r4b_09_odBoxOk 13
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_12 :
    b6r4b_09_odBoxOk 13
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_13 :
    b6r4b_09_odBoxOk 13
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_14 :
    b6r4b_09_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_15 :
    b6r4b_09_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_16 :
    b6r4b_09_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_17 :
    b6r4b_09_odBoxOk 13
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_18 :
    b6r4b_09_odBoxOk 13
      ⟨83, 87, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_19 :
    b6r4b_09_odBoxOk 13
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_20 :
    b6r4b_09_odBoxOk 13
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_21 :
    b6r4b_09_odBoxOk 13
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_22 :
    b6r4b_09_odBoxOk 13
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_23 :
    b6r4b_09_odBoxOk 13
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_24 :
    b6r4b_09_odBoxOk 13
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_25 :
    b6r4b_09_odBoxOk 13
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_26 :
    b6r4b_09_odBoxOk 13
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_27 :
    b6r4b_09_odBoxOk 13
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_28 :
    b6r4b_09_odBoxOk 13
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_29 :
    b6r4b_09_odBoxOk 13
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_30 :
    b6r4b_09_odBoxOk 13
      ⟨131, 139, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_31 :
    b6r4b_09_odBoxOk 13
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_32 :
    b6r4b_09_odBoxOk 13
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_33 :
    b6r4b_09_odBoxOk 13
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_34 :
    b6r4b_09_odBoxOk 13
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_35 :
    b6r4b_09_odBoxOk 13
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_36 :
    b6r4b_09_odBoxOk 13
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od13_37 :
    b6r4b_09_odBoxOk 13
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_09_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_09_pPos b6r4b_09_pNeg b6r4b_09_pPosCol b6r4b_09_pNegCol
      10361 10368 27988 27992 20000 13
      48 1 14 1 b6r4b_09_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od13_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4b_09_od14_0 :
    b6r4b_09_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_1 :
    b6r4b_09_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_2 :
    b6r4b_09_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_3 :
    b6r4b_09_odBoxOk 14
      ⟨63, 64, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_4 :
    b6r4b_09_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_5 :
    b6r4b_09_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_6 :
    b6r4b_09_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_7 :
    b6r4b_09_odBoxOk 14
      ⟨67, 69, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_8 :
    b6r4b_09_odBoxOk 14
      ⟨69, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_9 :
    b6r4b_09_odBoxOk 14
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_10 :
    b6r4b_09_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_11 :
    b6r4b_09_odBoxOk 14
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_12 :
    b6r4b_09_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_13 :
    b6r4b_09_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_14 :
    b6r4b_09_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_15 :
    b6r4b_09_odBoxOk 14
      ⟨83, 87, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_16 :
    b6r4b_09_odBoxOk 14
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_17 :
    b6r4b_09_odBoxOk 14
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_18 :
    b6r4b_09_odBoxOk 14
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_19 :
    b6r4b_09_odBoxOk 14
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_20 :
    b6r4b_09_odBoxOk 14
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_21 :
    b6r4b_09_odBoxOk 14
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_22 :
    b6r4b_09_odBoxOk 14
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_23 :
    b6r4b_09_odBoxOk 14
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_24 :
    b6r4b_09_odBoxOk 14
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_25 :
    b6r4b_09_odBoxOk 14
      ⟨123, 131, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_26 :
    b6r4b_09_odBoxOk 14
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_27 :
    b6r4b_09_odBoxOk 14
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_28 :
    b6r4b_09_odBoxOk 14
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_29 :
    b6r4b_09_odBoxOk 14
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_30 :
    b6r4b_09_odBoxOk 14
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_31 :
    b6r4b_09_odBoxOk 14
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od14_32 :
    b6r4b_09_odBoxOk 14
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_09_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_09_pPos b6r4b_09_pNeg b6r4b_09_pPosCol b6r4b_09_pNegCol
      10361 10368 27988 27992 20000 14
      48 1 15 1 b6r4b_09_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od14_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4b_09_od15_0 :
    b6r4b_09_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_1 :
    b6r4b_09_odBoxOk 15
      ⟨65, 66, 4, 32, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_2 :
    b6r4b_09_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_3 :
    b6r4b_09_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_4 :
    b6r4b_09_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_5 :
    b6r4b_09_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_6 :
    b6r4b_09_odBoxOk 15
      ⟨35, 36, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_7 :
    b6r4b_09_odBoxOk 15
      ⟨36, 37, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_8 :
    b6r4b_09_odBoxOk 15
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_9 :
    b6r4b_09_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_10 :
    b6r4b_09_odBoxOk 15
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_11 :
    b6r4b_09_odBoxOk 15
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_12 :
    b6r4b_09_odBoxOk 15
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_13 :
    b6r4b_09_odBoxOk 15
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_14 :
    b6r4b_09_odBoxOk 15
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_15 :
    b6r4b_09_odBoxOk 15
      ⟨22, 23, 1, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_16 :
    b6r4b_09_odBoxOk 15
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_17 :
    b6r4b_09_odBoxOk 15
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_18 :
    b6r4b_09_odBoxOk 15
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_19 :
    b6r4b_09_odBoxOk 15
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_20 :
    b6r4b_09_odBoxOk 15
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_21 :
    b6r4b_09_odBoxOk 15
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_22 :
    b6r4b_09_odBoxOk 15
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_23 :
    b6r4b_09_odBoxOk 15
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_24 :
    b6r4b_09_odBoxOk 15
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_25 :
    b6r4b_09_odBoxOk 15
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_26 :
    b6r4b_09_odBoxOk 15
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_27 :
    b6r4b_09_odBoxOk 15
      ⟨34, 36, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_28 :
    b6r4b_09_odBoxOk 15
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_29 :
    b6r4b_09_odBoxOk 15
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_30 :
    b6r4b_09_odBoxOk 15
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_31 :
    b6r4b_09_odBoxOk 15
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_32 :
    b6r4b_09_odBoxOk 15
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od15_33 :
    b6r4b_09_odBoxOk 15
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_09_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_09_pPos b6r4b_09_pNeg b6r4b_09_pPosCol b6r4b_09_pNegCol
      10361 10368 27988 27992 20000 15
      48 1 16 1 b6r4b_09_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od15_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4b_09_od16_0 :
    b6r4b_09_odBoxOk 16
      ⟨68, 69, 4, 31, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_1 :
    b6r4b_09_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_2 :
    b6r4b_09_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_3 :
    b6r4b_09_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_4 :
    b6r4b_09_odBoxOk 16
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_5 :
    b6r4b_09_odBoxOk 16
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_6 :
    b6r4b_09_odBoxOk 16
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_7 :
    b6r4b_09_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_8 :
    b6r4b_09_odBoxOk 16
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_9 :
    b6r4b_09_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_10 :
    b6r4b_09_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_11 :
    b6r4b_09_odBoxOk 16
      ⟨43, 45, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_12 :
    b6r4b_09_odBoxOk 16
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_13 :
    b6r4b_09_odBoxOk 16
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_14 :
    b6r4b_09_odBoxOk 16
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_15 :
    b6r4b_09_odBoxOk 16
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_16 :
    b6r4b_09_odBoxOk 16
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_17 :
    b6r4b_09_odBoxOk 16
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_18 :
    b6r4b_09_odBoxOk 16
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_19 :
    b6r4b_09_odBoxOk 16
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_20 :
    b6r4b_09_odBoxOk 16
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_21 :
    b6r4b_09_odBoxOk 16
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_22 :
    b6r4b_09_odBoxOk 16
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_23 :
    b6r4b_09_odBoxOk 16
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_24 :
    b6r4b_09_odBoxOk 16
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_25 :
    b6r4b_09_odBoxOk 16
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_26 :
    b6r4b_09_odBoxOk 16
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_27 :
    b6r4b_09_odBoxOk 16
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od16_28 :
    b6r4b_09_odBoxOk 16
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_09_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_09_pPos b6r4b_09_pNeg b6r4b_09_pPosCol b6r4b_09_pNegCol
      10361 10368 27988 27992 20000 16
      48 1 17 1 b6r4b_09_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od16_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4b_09_od17_0 :
    b6r4b_09_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_1 :
    b6r4b_09_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_2 :
    b6r4b_09_odBoxOk 17
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_3 :
    b6r4b_09_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_4 :
    b6r4b_09_odBoxOk 17
      ⟨38, 39, 2, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_5 :
    b6r4b_09_odBoxOk 17
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_6 :
    b6r4b_09_odBoxOk 17
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_7 :
    b6r4b_09_odBoxOk 17
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_8 :
    b6r4b_09_odBoxOk 17
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_9 :
    b6r4b_09_odBoxOk 17
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_10 :
    b6r4b_09_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_11 :
    b6r4b_09_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_12 :
    b6r4b_09_odBoxOk 17
      ⟨23, 24, 1, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_13 :
    b6r4b_09_odBoxOk 17
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_14 :
    b6r4b_09_odBoxOk 17
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_15 :
    b6r4b_09_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_16 :
    b6r4b_09_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_17 :
    b6r4b_09_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_18 :
    b6r4b_09_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_19 :
    b6r4b_09_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_20 :
    b6r4b_09_odBoxOk 17
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_21 :
    b6r4b_09_odBoxOk 17
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_22 :
    b6r4b_09_odBoxOk 17
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_23 :
    b6r4b_09_odBoxOk 17
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_24 :
    b6r4b_09_odBoxOk 17
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_25 :
    b6r4b_09_odBoxOk 17
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_26 :
    b6r4b_09_odBoxOk 17
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_27 :
    b6r4b_09_odBoxOk 17
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_28 :
    b6r4b_09_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od17_29 :
    b6r4b_09_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_09_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_09_pPos b6r4b_09_pNeg b6r4b_09_pPosCol b6r4b_09_pNegCol
      10361 10368 27988 27992 20000 17
      48 1 18 1 b6r4b_09_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od17_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4b_09_od18_0 :
    b6r4b_09_odBoxOk 18
      ⟨76, 77, 4, 29, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_1 :
    b6r4b_09_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_2 :
    b6r4b_09_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_3 :
    b6r4b_09_odBoxOk 18
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_4 :
    b6r4b_09_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_5 :
    b6r4b_09_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_6 :
    b6r4b_09_odBoxOk 18
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_7 :
    b6r4b_09_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_8 :
    b6r4b_09_odBoxOk 18
      ⟨89, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_9 :
    b6r4b_09_odBoxOk 18
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_10 :
    b6r4b_09_odBoxOk 18
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_11 :
    b6r4b_09_odBoxOk 18
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_12 :
    b6r4b_09_odBoxOk 18
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_13 :
    b6r4b_09_odBoxOk 18
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_14 :
    b6r4b_09_odBoxOk 18
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_15 :
    b6r4b_09_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_16 :
    b6r4b_09_odBoxOk 18
      ⟨121, 129, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_17 :
    b6r4b_09_odBoxOk 18
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_18 :
    b6r4b_09_odBoxOk 18
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_19 :
    b6r4b_09_odBoxOk 18
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_20 :
    b6r4b_09_odBoxOk 18
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_21 :
    b6r4b_09_odBoxOk 18
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_22 :
    b6r4b_09_odBoxOk 18
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_23 :
    b6r4b_09_odBoxOk 18
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od18_24 :
    b6r4b_09_odBoxOk 18
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_09_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_09_pPos b6r4b_09_pNeg b6r4b_09_pPosCol b6r4b_09_pNegCol
      10361 10368 27988 27992 20000 18
      48 1 19 1 b6r4b_09_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od18_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4b_09_od19_0 :
    b6r4b_09_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_1 :
    b6r4b_09_odBoxOk 19
      ⟨81, 82, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_2 :
    b6r4b_09_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_3 :
    b6r4b_09_odBoxOk 19
      ⟨83, 85, 4, 28, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_4 :
    b6r4b_09_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_5 :
    b6r4b_09_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_6 :
    b6r4b_09_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_7 :
    b6r4b_09_odBoxOk 19
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_8 :
    b6r4b_09_odBoxOk 19
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_9 :
    b6r4b_09_odBoxOk 19
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_10 :
    b6r4b_09_odBoxOk 19
      ⟨97, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_11 :
    b6r4b_09_odBoxOk 19
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_12 :
    b6r4b_09_odBoxOk 19
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_13 :
    b6r4b_09_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_14 :
    b6r4b_09_odBoxOk 19
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_15 :
    b6r4b_09_odBoxOk 19
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_16 :
    b6r4b_09_odBoxOk 19
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_17 :
    b6r4b_09_odBoxOk 19
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_18 :
    b6r4b_09_odBoxOk 19
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_19 :
    b6r4b_09_odBoxOk 19
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_20 :
    b6r4b_09_odBoxOk 19
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_21 :
    b6r4b_09_odBoxOk 19
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_22 :
    b6r4b_09_odBoxOk 19
      ⟨145, 153, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_23 :
    b6r4b_09_odBoxOk 19
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_24 :
    b6r4b_09_odBoxOk 19
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_25 :
    b6r4b_09_odBoxOk 19
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_26 :
    b6r4b_09_odBoxOk 19
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od19_27 :
    b6r4b_09_odBoxOk 19
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_09_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_09_pPos b6r4b_09_pNeg b6r4b_09_pPosCol b6r4b_09_pNegCol
      10361 10368 27988 27992 20000 19
      48 1 20 1 b6r4b_09_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od19_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4b_09_od20_0 :
    b6r4b_09_odBoxOk 20
      ⟨42, 43, 2, 27, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_1 :
    b6r4b_09_odBoxOk 20
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_2 :
    b6r4b_09_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_3 :
    b6r4b_09_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_4 :
    b6r4b_09_odBoxOk 20
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_5 :
    b6r4b_09_odBoxOk 20
      ⟨93, 97, 4, 25, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_6 :
    b6r4b_09_odBoxOk 20
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_7 :
    b6r4b_09_odBoxOk 20
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_8 :
    b6r4b_09_odBoxOk 20
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_9 :
    b6r4b_09_odBoxOk 20
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_10 :
    b6r4b_09_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_11 :
    b6r4b_09_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_12 :
    b6r4b_09_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_13 :
    b6r4b_09_odBoxOk 20
      ⟨125, 133, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_14 :
    b6r4b_09_odBoxOk 20
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_15 :
    b6r4b_09_odBoxOk 20
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_16 :
    b6r4b_09_odBoxOk 20
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_17 :
    b6r4b_09_odBoxOk 20
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_18 :
    b6r4b_09_odBoxOk 20
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_19 :
    b6r4b_09_odBoxOk 20
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od20_20 :
    b6r4b_09_odBoxOk 20
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_09_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_09_pPos b6r4b_09_pNeg b6r4b_09_pPosCol b6r4b_09_pNegCol
      10361 10368 27988 27992 20000 20
      48 1 21 1 b6r4b_09_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od20_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4b_09_od21_0 :
    b6r4b_09_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_1 :
    b6r4b_09_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_2 :
    b6r4b_09_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_3 :
    b6r4b_09_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_4 :
    b6r4b_09_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_5 :
    b6r4b_09_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_6 :
    b6r4b_09_odBoxOk 21
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_7 :
    b6r4b_09_odBoxOk 21
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_8 :
    b6r4b_09_odBoxOk 21
      ⟨103, 107, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_9 :
    b6r4b_09_odBoxOk 21
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_10 :
    b6r4b_09_odBoxOk 21
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_11 :
    b6r4b_09_odBoxOk 21
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_12 :
    b6r4b_09_odBoxOk 21
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_13 :
    b6r4b_09_odBoxOk 21
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_14 :
    b6r4b_09_odBoxOk 21
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_15 :
    b6r4b_09_odBoxOk 21
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_16 :
    b6r4b_09_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_17 :
    b6r4b_09_odBoxOk 21
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_18 :
    b6r4b_09_odBoxOk 21
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_19 :
    b6r4b_09_odBoxOk 21
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_20 :
    b6r4b_09_odBoxOk 21
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_21 :
    b6r4b_09_odBoxOk 21
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_22 :
    b6r4b_09_odBoxOk 21
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_23 :
    b6r4b_09_odBoxOk 21
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od21_24 :
    b6r4b_09_odBoxOk 21
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_09_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_09_pPos b6r4b_09_pNeg b6r4b_09_pPosCol b6r4b_09_pNegCol
      10361 10368 27988 27992 20000 21
      48 1 22 1 b6r4b_09_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od21_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4b_09_od22_0 :
    b6r4b_09_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_1 :
    b6r4b_09_odBoxOk 22
      ⟨94, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_2 :
    b6r4b_09_odBoxOk 22
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_3 :
    b6r4b_09_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_4 :
    b6r4b_09_odBoxOk 22
      ⟨99, 103, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_5 :
    b6r4b_09_odBoxOk 22
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_6 :
    b6r4b_09_odBoxOk 22
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_7 :
    b6r4b_09_odBoxOk 22
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_8 :
    b6r4b_09_odBoxOk 22
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_9 :
    b6r4b_09_odBoxOk 22
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_10 :
    b6r4b_09_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_11 :
    b6r4b_09_odBoxOk 22
      ⟨127, 135, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_12 :
    b6r4b_09_odBoxOk 22
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_13 :
    b6r4b_09_odBoxOk 22
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_14 :
    b6r4b_09_odBoxOk 22
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_15 :
    b6r4b_09_odBoxOk 22
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_16 :
    b6r4b_09_odBoxOk 22
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_17 :
    b6r4b_09_odBoxOk 22
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od22_18 :
    b6r4b_09_odBoxOk 22
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_09_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_09_pPos b6r4b_09_pNeg b6r4b_09_pPosCol b6r4b_09_pNegCol
      10361 10368 27988 27992 20000 22
      48 1 23 1 b6r4b_09_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od22_18 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
