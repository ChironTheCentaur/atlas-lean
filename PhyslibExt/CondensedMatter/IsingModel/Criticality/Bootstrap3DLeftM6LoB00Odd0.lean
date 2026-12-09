/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB00Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5120, 0.5145] x [0.7000, 0.7500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..2]` for `lm6LoB00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB00_od0_0 :
    lm6LoB00_odBoxOk 0 ⟨24, 25, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_1 :
    lm6LoB00_odBoxOk 0 ⟨25, 27, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_2 :
    lm6LoB00_odBoxOk 0 ⟨27, 29, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_3 :
    lm6LoB00_odBoxOk 0 ⟨29, 31, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_4 :
    lm6LoB00_odBoxOk 0 ⟨31, 33, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_5 :
    lm6LoB00_odBoxOk 0 ⟨33, 35, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_6 :
    lm6LoB00_odBoxOk 0 ⟨35, 37, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_7 :
    lm6LoB00_odBoxOk 0 ⟨37, 39, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_8 :
    lm6LoB00_odBoxOk 0 ⟨39, 41, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_9 :
    lm6LoB00_odBoxOk 0 ⟨41, 43, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_10 :
    lm6LoB00_odBoxOk 0 ⟨43, 47, 8, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_11 :
    lm6LoB00_odBoxOk 0 ⟨47, 51, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_12 :
    lm6LoB00_odBoxOk 0 ⟨51, 55, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_13 :
    lm6LoB00_odBoxOk 0 ⟨55, 59, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_14 :
    lm6LoB00_odBoxOk 0 ⟨59, 67, 8, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_15 :
    lm6LoB00_odBoxOk 0 ⟨67, 75, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_16 :
    lm6LoB00_odBoxOk 0 ⟨75, 83, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_17 :
    lm6LoB00_odBoxOk 0 ⟨83, 91, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_18 :
    lm6LoB00_odBoxOk 0 ⟨91, 99, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_19 :
    lm6LoB00_odBoxOk 0 ⟨99, 115, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_20 :
    lm6LoB00_odBoxOk 0 ⟨115, 131, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_21 :
    lm6LoB00_odBoxOk 0 ⟨262, 291, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od0_22 :
    lm6LoB00_odBoxOk 0 ⟨291, 320, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoB00_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB00_pPos lm6LoB00_pNeg
      lm6LoB00_pPosCol lm6LoB00_pNegCol 1024 1029 1400 1500 2000 0
      20 1 3 1 lm6LoB00_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od0_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB00_od1_0 :
    lm6LoB00_odBoxOk 1 ⟨32, 33, 16, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_1 :
    lm6LoB00_odBoxOk 1 ⟨33, 34, 16, 18, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_2 :
    lm6LoB00_odBoxOk 1 ⟨34, 35, 16, 18, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_3 :
    lm6LoB00_odBoxOk 1 ⟨35, 37, 16, 18, 10, 5, true⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_4 :
    lm6LoB00_odBoxOk 1 ⟨37, 39, 16, 18, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_5 :
    lm6LoB00_odBoxOk 1 ⟨39, 41, 16, 18, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_6 :
    lm6LoB00_odBoxOk 1 ⟨41, 43, 16, 18, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_7 :
    lm6LoB00_odBoxOk 1 ⟨43, 45, 16, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_8 :
    lm6LoB00_odBoxOk 1 ⟨45, 47, 16, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_9 :
    lm6LoB00_odBoxOk 1 ⟨47, 49, 16, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_10 :
    lm6LoB00_odBoxOk 1 ⟨49, 51, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_11 :
    lm6LoB00_odBoxOk 1 ⟨51, 53, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_12 :
    lm6LoB00_odBoxOk 1 ⟨53, 55, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_13 :
    lm6LoB00_odBoxOk 1 ⟨55, 57, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_14 :
    lm6LoB00_odBoxOk 1 ⟨57, 61, 16, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_15 :
    lm6LoB00_odBoxOk 1 ⟨61, 65, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_16 :
    lm6LoB00_odBoxOk 1 ⟨65, 69, 16, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_17 :
    lm6LoB00_odBoxOk 1 ⟨69, 73, 16, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_18 :
    lm6LoB00_odBoxOk 1 ⟨73, 77, 16, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_19 :
    lm6LoB00_odBoxOk 1 ⟨77, 85, 16, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_20 :
    lm6LoB00_odBoxOk 1 ⟨85, 93, 16, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_21 :
    lm6LoB00_odBoxOk 1 ⟨93, 101, 16, 15, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_22 :
    lm6LoB00_odBoxOk 1 ⟨101, 109, 16, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_23 :
    lm6LoB00_odBoxOk 1 ⟨109, 117, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_24 :
    lm6LoB00_odBoxOk 1 ⟨117, 133, 16, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_25 :
    lm6LoB00_odBoxOk 1 ⟨133, 149, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_26 :
    lm6LoB00_odBoxOk 1 ⟨149, 165, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_27 :
    lm6LoB00_odBoxOk 1 ⟨165, 181, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_28 :
    lm6LoB00_odBoxOk 1 ⟨181, 213, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_29 :
    lm6LoB00_odBoxOk 1 ⟨213, 245, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_30 :
    lm6LoB00_odBoxOk 1 ⟨245, 277, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od1_31 :
    lm6LoB00_odBoxOk 1 ⟨277, 320, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoB00_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB00_pPos lm6LoB00_pNeg
      lm6LoB00_pPosCol lm6LoB00_pNegCol 1024 1029 1400 1500 2000 1
      20 1 2 1 lm6LoB00_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od1_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB00_od2_0 :
    lm6LoB00_odBoxOk 2 ⟨48, 49, 16, 17, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_1 :
    lm6LoB00_odBoxOk 2 ⟨49, 50, 16, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_2 :
    lm6LoB00_odBoxOk 2 ⟨25, 26, 8, 17, 10, 5, true⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_3 :
    lm6LoB00_odBoxOk 2 ⟨26, 27, 8, 17, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_4 :
    lm6LoB00_odBoxOk 2 ⟨27, 28, 8, 17, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_5 :
    lm6LoB00_odBoxOk 2 ⟨28, 29, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_6 :
    lm6LoB00_odBoxOk 2 ⟨29, 30, 8, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_7 :
    lm6LoB00_odBoxOk 2 ⟨15, 16, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_8 :
    lm6LoB00_odBoxOk 2 ⟨16, 17, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_9 :
    lm6LoB00_odBoxOk 2 ⟨17, 18, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_10 :
    lm6LoB00_odBoxOk 2 ⟨18, 19, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_11 :
    lm6LoB00_odBoxOk 2 ⟨19, 20, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_12 :
    lm6LoB00_odBoxOk 2 ⟨20, 21, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_13 :
    lm6LoB00_odBoxOk 2 ⟨21, 22, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_14 :
    lm6LoB00_odBoxOk 2 ⟨11, 12, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_15 :
    lm6LoB00_odBoxOk 2 ⟨12, 13, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_16 :
    lm6LoB00_odBoxOk 2 ⟨13, 14, 2, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_17 :
    lm6LoB00_odBoxOk 2 ⟨14, 15, 2, 13, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_18 :
    lm6LoB00_odBoxOk 2 ⟨15, 17, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_19 :
    lm6LoB00_odBoxOk 2 ⟨17, 19, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_20 :
    lm6LoB00_odBoxOk 2 ⟨19, 21, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_21 :
    lm6LoB00_odBoxOk 2 ⟨21, 23, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_22 :
    lm6LoB00_odBoxOk 2 ⟨23, 25, 2, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_23 :
    lm6LoB00_odBoxOk 2 ⟨25, 29, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_24 :
    lm6LoB00_odBoxOk 2 ⟨29, 33, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_25 :
    lm6LoB00_odBoxOk 2 ⟨66, 73, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB00_od2_26 :
    lm6LoB00_odBoxOk 2 ⟨73, 80, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoB00_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB00_pPos lm6LoB00_pNeg
      lm6LoB00_pPosCol lm6LoB00_pNegCol 1024 1029 1400 1500 2000 2
      20 1 3 1 lm6LoB00_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_od2_26 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
