/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5060, 0.5075] x [1.142187, 1.150000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..7]` for `lm3HiB01bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB01bbba_od0_0 :
    lm3HiB01bbba_odBoxOk 0 ⟨48, 49, 16, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_1 :
    lm3HiB01bbba_odBoxOk 0 ⟨49, 51, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_2 :
    lm3HiB01bbba_odBoxOk 0 ⟨51, 55, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_3 :
    lm3HiB01bbba_odBoxOk 0 ⟨55, 59, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_4 :
    lm3HiB01bbba_odBoxOk 0 ⟨59, 63, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_5 :
    lm3HiB01bbba_odBoxOk 0 ⟨63, 71, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_6 :
    lm3HiB01bbba_odBoxOk 0 ⟨71, 79, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_7 :
    lm3HiB01bbba_odBoxOk 0 ⟨79, 87, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_8 :
    lm3HiB01bbba_odBoxOk 0 ⟨87, 95, 16, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_9 :
    lm3HiB01bbba_odBoxOk 0 ⟨95, 111, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_10 :
    lm3HiB01bbba_odBoxOk 0 ⟨111, 127, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_11 :
    lm3HiB01bbba_odBoxOk 0 ⟨127, 143, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_12 :
    lm3HiB01bbba_odBoxOk 0 ⟨143, 159, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_13 :
    lm3HiB01bbba_odBoxOk 0 ⟨159, 175, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_14 :
    lm3HiB01bbba_odBoxOk 0 ⟨175, 207, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_15 :
    lm3HiB01bbba_odBoxOk 0 ⟨207, 239, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_16 :
    lm3HiB01bbba_odBoxOk 0 ⟨239, 271, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_17 :
    lm3HiB01bbba_odBoxOk 0 ⟨271, 303, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_18 :
    lm3HiB01bbba_odBoxOk 0 ⟨303, 335, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_19 :
    lm3HiB01bbba_odBoxOk 0 ⟨335, 367, 16, 12, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_20 :
    lm3HiB01bbba_odBoxOk 0 ⟨367, 431, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_21 :
    lm3HiB01bbba_odBoxOk 0 ⟨431, 495, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od0_22 :
    lm3HiB01bbba_odBoxOk 0 ⟨495, 512, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB01bbba_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000 0
      32 1 3 1 lm3HiB01bbba_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od0_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB01bbba_od1_0 :
    lm3HiB01bbba_odBoxOk 1 ⟨32, 33, 16, 30, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_1 :
    lm3HiB01bbba_odBoxOk 1 ⟨33, 35, 16, 30, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_2 :
    lm3HiB01bbba_odBoxOk 1 ⟨35, 37, 16, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_3 :
    lm3HiB01bbba_odBoxOk 1 ⟨37, 41, 16, 30, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_4 :
    lm3HiB01bbba_odBoxOk 1 ⟨41, 43, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_5 :
    lm3HiB01bbba_odBoxOk 1 ⟨43, 45, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_6 :
    lm3HiB01bbba_odBoxOk 1 ⟨45, 49, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_7 :
    lm3HiB01bbba_odBoxOk 1 ⟨49, 53, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_8 :
    lm3HiB01bbba_odBoxOk 1 ⟨53, 57, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_9 :
    lm3HiB01bbba_odBoxOk 1 ⟨57, 61, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_10 :
    lm3HiB01bbba_odBoxOk 1 ⟨61, 65, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_11 :
    lm3HiB01bbba_odBoxOk 1 ⟨65, 69, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_12 :
    lm3HiB01bbba_odBoxOk 1 ⟨69, 77, 16, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_13 :
    lm3HiB01bbba_odBoxOk 1 ⟨77, 85, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_14 :
    lm3HiB01bbba_odBoxOk 1 ⟨85, 93, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_15 :
    lm3HiB01bbba_odBoxOk 1 ⟨93, 101, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_16 :
    lm3HiB01bbba_odBoxOk 1 ⟨101, 109, 16, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_17 :
    lm3HiB01bbba_odBoxOk 1 ⟨109, 125, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_18 :
    lm3HiB01bbba_odBoxOk 1 ⟨125, 141, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_19 :
    lm3HiB01bbba_odBoxOk 1 ⟨141, 157, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_20 :
    lm3HiB01bbba_odBoxOk 1 ⟨157, 173, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_21 :
    lm3HiB01bbba_odBoxOk 1 ⟨173, 189, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_22 :
    lm3HiB01bbba_odBoxOk 1 ⟨189, 221, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_23 :
    lm3HiB01bbba_odBoxOk 1 ⟨221, 253, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_24 :
    lm3HiB01bbba_odBoxOk 1 ⟨253, 285, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_25 :
    lm3HiB01bbba_odBoxOk 1 ⟨285, 317, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_26 :
    lm3HiB01bbba_odBoxOk 1 ⟨317, 349, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_27 :
    lm3HiB01bbba_odBoxOk 1 ⟨349, 413, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_28 :
    lm3HiB01bbba_odBoxOk 1 ⟨413, 477, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od1_29 :
    lm3HiB01bbba_odBoxOk 1 ⟨477, 512, 16, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB01bbba_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000 1
      32 1 2 1 lm3HiB01bbba_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od1_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB01bbba_od2_0 :
    lm3HiB01bbba_odBoxOk 2 ⟨24, 25, 8, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_1 :
    lm3HiB01bbba_odBoxOk 2 ⟨25, 26, 8, 29, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_2 :
    lm3HiB01bbba_odBoxOk 2 ⟨52, 53, 16, 29, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_3 :
    lm3HiB01bbba_odBoxOk 2 ⟨53, 54, 16, 29, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_4 :
    lm3HiB01bbba_odBoxOk 2 ⟨27, 28, 8, 29, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_5 :
    lm3HiB01bbba_odBoxOk 2 ⟨56, 57, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_6 :
    lm3HiB01bbba_odBoxOk 2 ⟨57, 59, 16, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_7 :
    lm3HiB01bbba_odBoxOk 2 ⟨59, 61, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_8 :
    lm3HiB01bbba_odBoxOk 2 ⟨61, 65, 16, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_9 :
    lm3HiB01bbba_odBoxOk 2 ⟨65, 69, 16, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_10 :
    lm3HiB01bbba_odBoxOk 2 ⟨69, 73, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_11 :
    lm3HiB01bbba_odBoxOk 2 ⟨73, 81, 16, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_12 :
    lm3HiB01bbba_odBoxOk 2 ⟨81, 89, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_13 :
    lm3HiB01bbba_odBoxOk 2 ⟨89, 97, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_14 :
    lm3HiB01bbba_odBoxOk 2 ⟨97, 105, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_15 :
    lm3HiB01bbba_odBoxOk 2 ⟨105, 121, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_16 :
    lm3HiB01bbba_odBoxOk 2 ⟨121, 137, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_17 :
    lm3HiB01bbba_odBoxOk 2 ⟨137, 153, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_18 :
    lm3HiB01bbba_odBoxOk 2 ⟨153, 169, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_19 :
    lm3HiB01bbba_odBoxOk 2 ⟨169, 185, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_20 :
    lm3HiB01bbba_odBoxOk 2 ⟨185, 217, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_21 :
    lm3HiB01bbba_odBoxOk 2 ⟨217, 249, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_22 :
    lm3HiB01bbba_odBoxOk 2 ⟨249, 281, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_23 :
    lm3HiB01bbba_odBoxOk 2 ⟨281, 313, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_24 :
    lm3HiB01bbba_odBoxOk 2 ⟨313, 345, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_25 :
    lm3HiB01bbba_odBoxOk 2 ⟨345, 409, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_26 :
    lm3HiB01bbba_odBoxOk 2 ⟨409, 473, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od2_27 :
    lm3HiB01bbba_odBoxOk 2 ⟨473, 512, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB01bbba_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000 2
      32 1 3 1 lm3HiB01bbba_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od2_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB01bbba_od3_0 :
    lm3HiB01bbba_odBoxOk 3 ⟨16, 17, 4, 28, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_1 :
    lm3HiB01bbba_odBoxOk 3 ⟨17, 18, 4, 28, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_2 :
    lm3HiB01bbba_odBoxOk 3 ⟨36, 37, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_3 :
    lm3HiB01bbba_odBoxOk 3 ⟨37, 38, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_4 :
    lm3HiB01bbba_odBoxOk 3 ⟨38, 39, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_5 :
    lm3HiB01bbba_odBoxOk 3 ⟨39, 40, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_6 :
    lm3HiB01bbba_odBoxOk 3 ⟨40, 41, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_7 :
    lm3HiB01bbba_odBoxOk 3 ⟨41, 43, 8, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_8 :
    lm3HiB01bbba_odBoxOk 3 ⟨43, 45, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_9 :
    lm3HiB01bbba_odBoxOk 3 ⟨45, 47, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_10 :
    lm3HiB01bbba_odBoxOk 3 ⟨47, 51, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_11 :
    lm3HiB01bbba_odBoxOk 3 ⟨51, 55, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_12 :
    lm3HiB01bbba_odBoxOk 3 ⟨55, 59, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_13 :
    lm3HiB01bbba_odBoxOk 3 ⟨59, 67, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_14 :
    lm3HiB01bbba_odBoxOk 3 ⟨67, 75, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_15 :
    lm3HiB01bbba_odBoxOk 3 ⟨75, 83, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_16 :
    lm3HiB01bbba_odBoxOk 3 ⟨83, 91, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_17 :
    lm3HiB01bbba_odBoxOk 3 ⟨91, 99, 8, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_18 :
    lm3HiB01bbba_odBoxOk 3 ⟨99, 115, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_19 :
    lm3HiB01bbba_odBoxOk 3 ⟨115, 131, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_20 :
    lm3HiB01bbba_odBoxOk 3 ⟨131, 147, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_21 :
    lm3HiB01bbba_odBoxOk 3 ⟨147, 163, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_22 :
    lm3HiB01bbba_odBoxOk 3 ⟨163, 179, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_23 :
    lm3HiB01bbba_odBoxOk 3 ⟨179, 211, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_24 :
    lm3HiB01bbba_odBoxOk 3 ⟨211, 243, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od3_25 :
    lm3HiB01bbba_odBoxOk 3 ⟨243, 256, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB01bbba_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000 3
      32 1 4 1 lm3HiB01bbba_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od3_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB01bbba_od4_0 :
    lm3HiB01bbba_odBoxOk 4 ⟨20, 21, 4, 27, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_1 :
    lm3HiB01bbba_odBoxOk 4 ⟨21, 22, 4, 27, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_2 :
    lm3HiB01bbba_odBoxOk 4 ⟨22, 23, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_3 :
    lm3HiB01bbba_odBoxOk 4 ⟨23, 24, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_4 :
    lm3HiB01bbba_odBoxOk 4 ⟨12, 13, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_5 :
    lm3HiB01bbba_odBoxOk 4 ⟨13, 14, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_6 :
    lm3HiB01bbba_odBoxOk 4 ⟨14, 15, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_7 :
    lm3HiB01bbba_odBoxOk 4 ⟨15, 16, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_8 :
    lm3HiB01bbba_odBoxOk 4 ⟨8, 9, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_9 :
    lm3HiB01bbba_odBoxOk 4 ⟨9, 10, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_10 :
    lm3HiB01bbba_odBoxOk 4 ⟨10, 11, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_11 :
    lm3HiB01bbba_odBoxOk 4 ⟨11, 12, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_12 :
    lm3HiB01bbba_odBoxOk 4 ⟨12, 14, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_13 :
    lm3HiB01bbba_odBoxOk 4 ⟨14, 16, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_14 :
    lm3HiB01bbba_odBoxOk 4 ⟨16, 18, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_15 :
    lm3HiB01bbba_odBoxOk 4 ⟨18, 20, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_16 :
    lm3HiB01bbba_odBoxOk 4 ⟨20, 22, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_17 :
    lm3HiB01bbba_odBoxOk 4 ⟨22, 26, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_18 :
    lm3HiB01bbba_odBoxOk 4 ⟨26, 30, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od4_19 :
    lm3HiB01bbba_odBoxOk 4 ⟨30, 32, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB01bbba_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000 4
      32 1 5 1 lm3HiB01bbba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od4_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB01bbba_od5_0 :
    lm3HiB01bbba_odBoxOk 5 ⟨24, 25, 4, 26, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_1 :
    lm3HiB01bbba_odBoxOk 5 ⟨25, 26, 4, 26, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_2 :
    lm3HiB01bbba_odBoxOk 5 ⟨52, 53, 8, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_3 :
    lm3HiB01bbba_odBoxOk 5 ⟨53, 54, 8, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_4 :
    lm3HiB01bbba_odBoxOk 5 ⟨54, 55, 8, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_5 :
    lm3HiB01bbba_odBoxOk 5 ⟨55, 56, 8, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_6 :
    lm3HiB01bbba_odBoxOk 5 ⟨56, 57, 8, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_7 :
    lm3HiB01bbba_odBoxOk 5 ⟨57, 59, 8, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_8 :
    lm3HiB01bbba_odBoxOk 5 ⟨59, 61, 8, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_9 :
    lm3HiB01bbba_odBoxOk 5 ⟨61, 65, 8, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_10 :
    lm3HiB01bbba_odBoxOk 5 ⟨65, 69, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_11 :
    lm3HiB01bbba_odBoxOk 5 ⟨69, 73, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_12 :
    lm3HiB01bbba_odBoxOk 5 ⟨73, 81, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_13 :
    lm3HiB01bbba_odBoxOk 5 ⟨81, 89, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_14 :
    lm3HiB01bbba_odBoxOk 5 ⟨89, 97, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_15 :
    lm3HiB01bbba_odBoxOk 5 ⟨97, 105, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_16 :
    lm3HiB01bbba_odBoxOk 5 ⟨105, 121, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_17 :
    lm3HiB01bbba_odBoxOk 5 ⟨121, 137, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_18 :
    lm3HiB01bbba_odBoxOk 5 ⟨137, 153, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_19 :
    lm3HiB01bbba_odBoxOk 5 ⟨153, 169, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_20 :
    lm3HiB01bbba_odBoxOk 5 ⟨169, 185, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_21 :
    lm3HiB01bbba_odBoxOk 5 ⟨185, 217, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_22 :
    lm3HiB01bbba_odBoxOk 5 ⟨217, 249, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od5_23 :
    lm3HiB01bbba_odBoxOk 5 ⟨249, 256, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB01bbba_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000 5
      32 1 6 1 lm3HiB01bbba_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od5_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB01bbba_od6_0 :
    lm3HiB01bbba_odBoxOk 6 ⟨28, 29, 4, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_1 :
    lm3HiB01bbba_odBoxOk 6 ⟨29, 31, 4, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_2 :
    lm3HiB01bbba_odBoxOk 6 ⟨31, 33, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_3 :
    lm3HiB01bbba_odBoxOk 6 ⟨33, 35, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_4 :
    lm3HiB01bbba_odBoxOk 6 ⟨35, 37, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_5 :
    lm3HiB01bbba_odBoxOk 6 ⟨37, 41, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_6 :
    lm3HiB01bbba_odBoxOk 6 ⟨41, 45, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_7 :
    lm3HiB01bbba_odBoxOk 6 ⟨45, 49, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_8 :
    lm3HiB01bbba_odBoxOk 6 ⟨49, 53, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_9 :
    lm3HiB01bbba_odBoxOk 6 ⟨53, 61, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_10 :
    lm3HiB01bbba_odBoxOk 6 ⟨61, 69, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_11 :
    lm3HiB01bbba_odBoxOk 6 ⟨69, 77, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_12 :
    lm3HiB01bbba_odBoxOk 6 ⟨77, 85, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_13 :
    lm3HiB01bbba_odBoxOk 6 ⟨85, 93, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_14 :
    lm3HiB01bbba_odBoxOk 6 ⟨93, 109, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_15 :
    lm3HiB01bbba_odBoxOk 6 ⟨109, 125, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od6_16 :
    lm3HiB01bbba_odBoxOk 6 ⟨125, 128, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB01bbba_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000 6
      32 1 7 1 lm3HiB01bbba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od6_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB01bbba_od7_0 :
    lm3HiB01bbba_odBoxOk 7 ⟨32, 33, 4, 24, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_1 :
    lm3HiB01bbba_odBoxOk 7 ⟨33, 34, 4, 24, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_2 :
    lm3HiB01bbba_odBoxOk 7 ⟨68, 69, 8, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_3 :
    lm3HiB01bbba_odBoxOk 7 ⟨69, 71, 8, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_4 :
    lm3HiB01bbba_odBoxOk 7 ⟨71, 73, 8, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_5 :
    lm3HiB01bbba_odBoxOk 7 ⟨73, 75, 8, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_6 :
    lm3HiB01bbba_odBoxOk 7 ⟨75, 79, 8, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_7 :
    lm3HiB01bbba_odBoxOk 7 ⟨79, 83, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_8 :
    lm3HiB01bbba_odBoxOk 7 ⟨83, 87, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_9 :
    lm3HiB01bbba_odBoxOk 7 ⟨87, 95, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_10 :
    lm3HiB01bbba_odBoxOk 7 ⟨95, 103, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_11 :
    lm3HiB01bbba_odBoxOk 7 ⟨103, 111, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_12 :
    lm3HiB01bbba_odBoxOk 7 ⟨111, 127, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_13 :
    lm3HiB01bbba_odBoxOk 7 ⟨127, 143, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_14 :
    lm3HiB01bbba_odBoxOk 7 ⟨143, 159, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_15 :
    lm3HiB01bbba_odBoxOk 7 ⟨159, 175, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_16 :
    lm3HiB01bbba_odBoxOk 7 ⟨175, 191, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_17 :
    lm3HiB01bbba_odBoxOk 7 ⟨191, 223, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_18 :
    lm3HiB01bbba_odBoxOk 7 ⟨223, 255, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od7_19 :
    lm3HiB01bbba_odBoxOk 7 ⟨255, 256, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB01bbba_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000 7
      32 1 8 1 lm3HiB01bbba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od7_19 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
