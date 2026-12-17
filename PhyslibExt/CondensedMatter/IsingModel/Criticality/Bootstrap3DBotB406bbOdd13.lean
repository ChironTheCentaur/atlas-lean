/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB406bbCore

/-!
# Mixed Odd Chunk 13 for `[0.5177,0.5184]x[1.3525,1.355]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..19]` for `b4_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_06bb_od16_0 :
    b4_06bb_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_1 :
    b4_06bb_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_2 :
    b4_06bb_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_3 :
    b4_06bb_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_4 :
    b4_06bb_odBoxOk 16
      ⟨72, 73, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_5 :
    b4_06bb_odBoxOk 16
      ⟨73, 74, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_6 :
    b4_06bb_odBoxOk 16
      ⟨74, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_7 :
    b4_06bb_odBoxOk 16
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_8 :
    b4_06bb_odBoxOk 16
      ⟨77, 79, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_9 :
    b4_06bb_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_10 :
    b4_06bb_odBoxOk 16
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_11 :
    b4_06bb_odBoxOk 16
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_12 :
    b4_06bb_odBoxOk 16
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_13 :
    b4_06bb_odBoxOk 16
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_14 :
    b4_06bb_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_15 :
    b4_06bb_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_16 :
    b4_06bb_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_17 :
    b4_06bb_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_18 :
    b4_06bb_odBoxOk 16
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_19 :
    b4_06bb_odBoxOk 16
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_20 :
    b4_06bb_odBoxOk 16
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_21 :
    b4_06bb_odBoxOk 16
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_22 :
    b4_06bb_odBoxOk 16
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_23 :
    b4_06bb_odBoxOk 16
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_24 :
    b4_06bb_odBoxOk 16
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_25 :
    b4_06bb_odBoxOk 16
      ⟨111, 115, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_26 :
    b4_06bb_odBoxOk 16
      ⟨115, 119, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_27 :
    b4_06bb_odBoxOk 16
      ⟨119, 123, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_28 :
    b4_06bb_odBoxOk 16
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_29 :
    b4_06bb_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_30 :
    b4_06bb_odBoxOk 16
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_31 :
    b4_06bb_odBoxOk 16
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_32 :
    b4_06bb_odBoxOk 16
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_33 :
    b4_06bb_odBoxOk 16
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_34 :
    b4_06bb_odBoxOk 16
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_35 :
    b4_06bb_odBoxOk 16
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_36 :
    b4_06bb_odBoxOk 16
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_37 :
    b4_06bb_odBoxOk 16
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_38 :
    b4_06bb_odBoxOk 16
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_39 :
    b4_06bb_odBoxOk 16
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_40 :
    b4_06bb_odBoxOk 16
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_41 :
    b4_06bb_odBoxOk 16
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_42 :
    b4_06bb_odBoxOk 16
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od16_43 :
    b4_06bb_odBoxOk 16
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_06bb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06bb_pPos b4_06bb_pNeg b4_06bb_pPosCol b4_06bb_pNegCol
      5177 5184 13525 13550 10000 16
      48 1 17 1 b4_06bb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od16_43 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_06bb_od17_0 :
    b4_06bb_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_1 :
    b4_06bb_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_2 :
    b4_06bb_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_3 :
    b4_06bb_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_4 :
    b4_06bb_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_5 :
    b4_06bb_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_6 :
    b4_06bb_odBoxOk 17
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_7 :
    b4_06bb_odBoxOk 17
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_8 :
    b4_06bb_odBoxOk 17
      ⟨80, 81, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_9 :
    b4_06bb_odBoxOk 17
      ⟨81, 82, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_10 :
    b4_06bb_odBoxOk 17
      ⟨41, 42, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_11 :
    b4_06bb_odBoxOk 17
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_12 :
    b4_06bb_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_13 :
    b4_06bb_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_14 :
    b4_06bb_odBoxOk 17
      ⟨45, 46, 2, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_15 :
    b4_06bb_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_16 :
    b4_06bb_odBoxOk 17
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_17 :
    b4_06bb_odBoxOk 17
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_18 :
    b4_06bb_odBoxOk 17
      ⟨49, 51, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_19 :
    b4_06bb_odBoxOk 17
      ⟨51, 53, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_20 :
    b4_06bb_odBoxOk 17
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_21 :
    b4_06bb_odBoxOk 17
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_22 :
    b4_06bb_odBoxOk 17
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_23 :
    b4_06bb_odBoxOk 17
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_24 :
    b4_06bb_odBoxOk 17
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_25 :
    b4_06bb_odBoxOk 17
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_26 :
    b4_06bb_odBoxOk 17
      ⟨65, 69, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_27 :
    b4_06bb_odBoxOk 17
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_28 :
    b4_06bb_odBoxOk 17
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_29 :
    b4_06bb_odBoxOk 17
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_30 :
    b4_06bb_odBoxOk 17
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_31 :
    b4_06bb_odBoxOk 17
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_32 :
    b4_06bb_odBoxOk 17
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od17_33 :
    b4_06bb_odBoxOk 17
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_06bb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06bb_pPos b4_06bb_pNeg b4_06bb_pPosCol b4_06bb_pNegCol
      5177 5184 13525 13550 10000 17
      48 1 18 1 b4_06bb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od17_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_06bb_od18_0 :
    b4_06bb_odBoxOk 18
      ⟨76, 77, 4, 29, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_1 :
    b4_06bb_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_2 :
    b4_06bb_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_3 :
    b4_06bb_odBoxOk 18
      ⟨79, 80, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_4 :
    b4_06bb_odBoxOk 18
      ⟨40, 41, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_5 :
    b4_06bb_odBoxOk 18
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_6 :
    b4_06bb_odBoxOk 18
      ⟨42, 43, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_7 :
    b4_06bb_odBoxOk 18
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_8 :
    b4_06bb_odBoxOk 18
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_9 :
    b4_06bb_odBoxOk 18
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_10 :
    b4_06bb_odBoxOk 18
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_11 :
    b4_06bb_odBoxOk 18
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_12 :
    b4_06bb_odBoxOk 18
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_13 :
    b4_06bb_odBoxOk 18
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_14 :
    b4_06bb_odBoxOk 18
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_15 :
    b4_06bb_odBoxOk 18
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_16 :
    b4_06bb_odBoxOk 18
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_17 :
    b4_06bb_odBoxOk 18
      ⟨53, 55, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_18 :
    b4_06bb_odBoxOk 18
      ⟨55, 57, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_19 :
    b4_06bb_odBoxOk 18
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_20 :
    b4_06bb_odBoxOk 18
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_21 :
    b4_06bb_odBoxOk 18
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_22 :
    b4_06bb_odBoxOk 18
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_23 :
    b4_06bb_odBoxOk 18
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_24 :
    b4_06bb_odBoxOk 18
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_25 :
    b4_06bb_odBoxOk 18
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_26 :
    b4_06bb_odBoxOk 18
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_27 :
    b4_06bb_odBoxOk 18
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_28 :
    b4_06bb_odBoxOk 18
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_29 :
    b4_06bb_odBoxOk 18
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_30 :
    b4_06bb_odBoxOk 18
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_31 :
    b4_06bb_odBoxOk 18
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_32 :
    b4_06bb_odBoxOk 18
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_33 :
    b4_06bb_odBoxOk 18
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_34 :
    b4_06bb_odBoxOk 18
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_35 :
    b4_06bb_odBoxOk 18
      ⟨89, 91, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_36 :
    b4_06bb_odBoxOk 18
      ⟨91, 95, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od18_37 :
    b4_06bb_odBoxOk 18
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b4_06bb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06bb_pPos b4_06bb_pNeg b4_06bb_pPosCol b4_06bb_pNegCol
      5177 5184 13525 13550 10000 18
      48 1 19 1 b4_06bb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od18_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_06bb_od19_0 :
    b4_06bb_odBoxOk 19
      ⟨40, 41, 2, 28, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_1 :
    b4_06bb_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_2 :
    b4_06bb_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_3 :
    b4_06bb_odBoxOk 19
      ⟨42, 43, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_4 :
    b4_06bb_odBoxOk 19
      ⟨43, 44, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_5 :
    b4_06bb_odBoxOk 19
      ⟨44, 45, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_6 :
    b4_06bb_odBoxOk 19
      ⟨45, 46, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_7 :
    b4_06bb_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_8 :
    b4_06bb_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_9 :
    b4_06bb_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_10 :
    b4_06bb_odBoxOk 19
      ⟨49, 50, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_11 :
    b4_06bb_odBoxOk 19
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_12 :
    b4_06bb_odBoxOk 19
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_13 :
    b4_06bb_odBoxOk 19
      ⟨26, 27, 1, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_14 :
    b4_06bb_odBoxOk 19
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_15 :
    b4_06bb_odBoxOk 19
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_16 :
    b4_06bb_odBoxOk 19
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_17 :
    b4_06bb_odBoxOk 19
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_18 :
    b4_06bb_odBoxOk 19
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_19 :
    b4_06bb_odBoxOk 19
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_20 :
    b4_06bb_odBoxOk 19
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_21 :
    b4_06bb_odBoxOk 19
      ⟨34, 36, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_22 :
    b4_06bb_odBoxOk 19
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_23 :
    b4_06bb_odBoxOk 19
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_24 :
    b4_06bb_odBoxOk 19
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_25 :
    b4_06bb_odBoxOk 19
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_26 :
    b4_06bb_odBoxOk 19
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_06bb_od19_27 :
    b4_06bb_odBoxOk 19
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_06bb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06bb_pPos b4_06bb_pNeg b4_06bb_pPosCol b4_06bb_pNegCol
      5177 5184 13525 13550 10000 19
      48 1 20 1 b4_06bb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_06bb_od19_27 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
