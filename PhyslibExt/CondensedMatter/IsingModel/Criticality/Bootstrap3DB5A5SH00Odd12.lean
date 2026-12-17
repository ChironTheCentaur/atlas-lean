/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5A5SH00Core

/-!
# Mixed Odd Chunk 12 for `[0.517,0.51735]x[1.382083,1.382792]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..19]` for `b5a5sh_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5a5sh_00_od15_0 :
    b5a5sh_00_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_1 :
    b5a5sh_00_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_2 :
    b5a5sh_00_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_3 :
    b5a5sh_00_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_4 :
    b5a5sh_00_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_5 :
    b5a5sh_00_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_6 :
    b5a5sh_00_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_7 :
    b5a5sh_00_odBoxOk 15
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_8 :
    b5a5sh_00_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_9 :
    b5a5sh_00_odBoxOk 15
      ⟨73, 75, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_10 :
    b5a5sh_00_odBoxOk 15
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_11 :
    b5a5sh_00_odBoxOk 15
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_12 :
    b5a5sh_00_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_13 :
    b5a5sh_00_odBoxOk 15
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_14 :
    b5a5sh_00_odBoxOk 15
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_15 :
    b5a5sh_00_odBoxOk 15
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_16 :
    b5a5sh_00_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_17 :
    b5a5sh_00_odBoxOk 15
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_18 :
    b5a5sh_00_odBoxOk 15
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_19 :
    b5a5sh_00_odBoxOk 15
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_20 :
    b5a5sh_00_odBoxOk 15
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_21 :
    b5a5sh_00_odBoxOk 15
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_22 :
    b5a5sh_00_odBoxOk 15
      ⟨99, 103, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_23 :
    b5a5sh_00_odBoxOk 15
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_24 :
    b5a5sh_00_odBoxOk 15
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_25 :
    b5a5sh_00_odBoxOk 15
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_26 :
    b5a5sh_00_odBoxOk 15
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_27 :
    b5a5sh_00_odBoxOk 15
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_28 :
    b5a5sh_00_odBoxOk 15
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_29 :
    b5a5sh_00_odBoxOk 15
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_30 :
    b5a5sh_00_odBoxOk 15
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_31 :
    b5a5sh_00_odBoxOk 15
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_32 :
    b5a5sh_00_odBoxOk 15
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_33 :
    b5a5sh_00_odBoxOk 15
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_34 :
    b5a5sh_00_odBoxOk 15
      ⟨147, 155, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_35 :
    b5a5sh_00_odBoxOk 15
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_36 :
    b5a5sh_00_odBoxOk 15
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_37 :
    b5a5sh_00_odBoxOk 15
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_38 :
    b5a5sh_00_odBoxOk 15
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od15_39 :
    b5a5sh_00_odBoxOk 15
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5a5sh_00_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 15
      48 1 16 1 b5a5sh_00_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od15_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5a5sh_00_od16_0 :
    b5a5sh_00_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_1 :
    b5a5sh_00_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_2 :
    b5a5sh_00_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_3 :
    b5a5sh_00_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_4 :
    b5a5sh_00_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_5 :
    b5a5sh_00_odBoxOk 16
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_6 :
    b5a5sh_00_odBoxOk 16
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_7 :
    b5a5sh_00_odBoxOk 16
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_8 :
    b5a5sh_00_odBoxOk 16
      ⟨38, 39, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_9 :
    b5a5sh_00_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_10 :
    b5a5sh_00_odBoxOk 16
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_11 :
    b5a5sh_00_odBoxOk 16
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_12 :
    b5a5sh_00_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_13 :
    b5a5sh_00_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_14 :
    b5a5sh_00_odBoxOk 16
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_15 :
    b5a5sh_00_odBoxOk 16
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_16 :
    b5a5sh_00_odBoxOk 16
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_17 :
    b5a5sh_00_odBoxOk 16
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_18 :
    b5a5sh_00_odBoxOk 16
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_19 :
    b5a5sh_00_odBoxOk 16
      ⟨49, 51, 2, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_20 :
    b5a5sh_00_odBoxOk 16
      ⟨51, 53, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_21 :
    b5a5sh_00_odBoxOk 16
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_22 :
    b5a5sh_00_odBoxOk 16
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_23 :
    b5a5sh_00_odBoxOk 16
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_24 :
    b5a5sh_00_odBoxOk 16
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_25 :
    b5a5sh_00_odBoxOk 16
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_26 :
    b5a5sh_00_odBoxOk 16
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_27 :
    b5a5sh_00_odBoxOk 16
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_28 :
    b5a5sh_00_odBoxOk 16
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_29 :
    b5a5sh_00_odBoxOk 16
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_30 :
    b5a5sh_00_odBoxOk 16
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_31 :
    b5a5sh_00_odBoxOk 16
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_32 :
    b5a5sh_00_odBoxOk 16
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_33 :
    b5a5sh_00_odBoxOk 16
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_34 :
    b5a5sh_00_odBoxOk 16
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_35 :
    b5a5sh_00_odBoxOk 16
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_36 :
    b5a5sh_00_odBoxOk 16
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_37 :
    b5a5sh_00_odBoxOk 16
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_38 :
    b5a5sh_00_odBoxOk 16
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od16_39 :
    b5a5sh_00_odBoxOk 16
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5a5sh_00_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 16
      48 1 17 1 b5a5sh_00_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od16_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5a5sh_00_od17_0 :
    b5a5sh_00_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_1 :
    b5a5sh_00_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_2 :
    b5a5sh_00_odBoxOk 17
      ⟨74, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_3 :
    b5a5sh_00_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_4 :
    b5a5sh_00_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_5 :
    b5a5sh_00_odBoxOk 17
      ⟨77, 78, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_6 :
    b5a5sh_00_odBoxOk 17
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_7 :
    b5a5sh_00_odBoxOk 17
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_8 :
    b5a5sh_00_odBoxOk 17
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_9 :
    b5a5sh_00_odBoxOk 17
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_10 :
    b5a5sh_00_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_11 :
    b5a5sh_00_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_12 :
    b5a5sh_00_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_13 :
    b5a5sh_00_odBoxOk 17
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_14 :
    b5a5sh_00_odBoxOk 17
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_15 :
    b5a5sh_00_odBoxOk 17
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_16 :
    b5a5sh_00_odBoxOk 17
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_17 :
    b5a5sh_00_odBoxOk 17
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_18 :
    b5a5sh_00_odBoxOk 17
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_19 :
    b5a5sh_00_odBoxOk 17
      ⟨103, 107, 4, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_20 :
    b5a5sh_00_odBoxOk 17
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_21 :
    b5a5sh_00_odBoxOk 17
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_22 :
    b5a5sh_00_odBoxOk 17
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_23 :
    b5a5sh_00_odBoxOk 17
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_24 :
    b5a5sh_00_odBoxOk 17
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_25 :
    b5a5sh_00_odBoxOk 17
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_26 :
    b5a5sh_00_odBoxOk 17
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_27 :
    b5a5sh_00_odBoxOk 17
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_28 :
    b5a5sh_00_odBoxOk 17
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_29 :
    b5a5sh_00_odBoxOk 17
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_30 :
    b5a5sh_00_odBoxOk 17
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_31 :
    b5a5sh_00_odBoxOk 17
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_32 :
    b5a5sh_00_odBoxOk 17
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_33 :
    b5a5sh_00_odBoxOk 17
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_34 :
    b5a5sh_00_odBoxOk 17
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_35 :
    b5a5sh_00_odBoxOk 17
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od17_36 :
    b5a5sh_00_odBoxOk 17
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5a5sh_00_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 17
      48 1 18 1 b5a5sh_00_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od17_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5a5sh_00_od18_0 :
    b5a5sh_00_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_1 :
    b5a5sh_00_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_2 :
    b5a5sh_00_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_3 :
    b5a5sh_00_odBoxOk 18
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_4 :
    b5a5sh_00_odBoxOk 18
      ⟨80, 81, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_5 :
    b5a5sh_00_odBoxOk 18
      ⟨81, 82, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_6 :
    b5a5sh_00_odBoxOk 18
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_7 :
    b5a5sh_00_odBoxOk 18
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_8 :
    b5a5sh_00_odBoxOk 18
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_9 :
    b5a5sh_00_odBoxOk 18
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_10 :
    b5a5sh_00_odBoxOk 18
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_11 :
    b5a5sh_00_odBoxOk 18
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_12 :
    b5a5sh_00_odBoxOk 18
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_13 :
    b5a5sh_00_odBoxOk 18
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_14 :
    b5a5sh_00_odBoxOk 18
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_15 :
    b5a5sh_00_odBoxOk 18
      ⟨25, 26, 1, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_16 :
    b5a5sh_00_odBoxOk 18
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_17 :
    b5a5sh_00_odBoxOk 18
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_18 :
    b5a5sh_00_odBoxOk 18
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_19 :
    b5a5sh_00_odBoxOk 18
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_20 :
    b5a5sh_00_odBoxOk 18
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_21 :
    b5a5sh_00_odBoxOk 18
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_22 :
    b5a5sh_00_odBoxOk 18
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_23 :
    b5a5sh_00_odBoxOk 18
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_24 :
    b5a5sh_00_odBoxOk 18
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_25 :
    b5a5sh_00_odBoxOk 18
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_26 :
    b5a5sh_00_odBoxOk 18
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_27 :
    b5a5sh_00_odBoxOk 18
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_28 :
    b5a5sh_00_odBoxOk 18
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_29 :
    b5a5sh_00_odBoxOk 18
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_30 :
    b5a5sh_00_odBoxOk 18
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_31 :
    b5a5sh_00_odBoxOk 18
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_32 :
    b5a5sh_00_odBoxOk 18
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_33 :
    b5a5sh_00_odBoxOk 18
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od18_34 :
    b5a5sh_00_odBoxOk 18
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5a5sh_00_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 18
      48 1 19 1 b5a5sh_00_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od18_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5a5sh_00_od19_0 :
    b5a5sh_00_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_1 :
    b5a5sh_00_odBoxOk 19
      ⟨81, 82, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_2 :
    b5a5sh_00_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_3 :
    b5a5sh_00_odBoxOk 19
      ⟨83, 84, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_4 :
    b5a5sh_00_odBoxOk 19
      ⟨84, 85, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_5 :
    b5a5sh_00_odBoxOk 19
      ⟨85, 87, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_6 :
    b5a5sh_00_odBoxOk 19
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_7 :
    b5a5sh_00_odBoxOk 19
      ⟨89, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_8 :
    b5a5sh_00_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_9 :
    b5a5sh_00_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_10 :
    b5a5sh_00_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_11 :
    b5a5sh_00_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_12 :
    b5a5sh_00_odBoxOk 19
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_13 :
    b5a5sh_00_odBoxOk 19
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_14 :
    b5a5sh_00_odBoxOk 19
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_15 :
    b5a5sh_00_odBoxOk 19
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_16 :
    b5a5sh_00_odBoxOk 19
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_17 :
    b5a5sh_00_odBoxOk 19
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_18 :
    b5a5sh_00_odBoxOk 19
      ⟨113, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_19 :
    b5a5sh_00_odBoxOk 19
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_20 :
    b5a5sh_00_odBoxOk 19
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_21 :
    b5a5sh_00_odBoxOk 19
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_22 :
    b5a5sh_00_odBoxOk 19
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_23 :
    b5a5sh_00_odBoxOk 19
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_24 :
    b5a5sh_00_odBoxOk 19
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_25 :
    b5a5sh_00_odBoxOk 19
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_26 :
    b5a5sh_00_odBoxOk 19
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_27 :
    b5a5sh_00_odBoxOk 19
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_28 :
    b5a5sh_00_odBoxOk 19
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_29 :
    b5a5sh_00_odBoxOk 19
      ⟨157, 165, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_30 :
    b5a5sh_00_odBoxOk 19
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_31 :
    b5a5sh_00_odBoxOk 19
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_32 :
    b5a5sh_00_odBoxOk 19
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od19_33 :
    b5a5sh_00_odBoxOk 19
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5a5sh_00_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 19
      48 1 20 1 b5a5sh_00_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od19_33 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
