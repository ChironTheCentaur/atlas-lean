/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR20Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5145, 0.5170] x [0.5200, 0.5350]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..2]` for `lm6LoAR20` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAR20_od0_0 :
    lm6LoAR20_odBoxOk 0 ⟨24, 25, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_1 :
    lm6LoAR20_odBoxOk 0 ⟨25, 27, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_2 :
    lm6LoAR20_odBoxOk 0 ⟨27, 29, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_3 :
    lm6LoAR20_odBoxOk 0 ⟨29, 31, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_4 :
    lm6LoAR20_odBoxOk 0 ⟨31, 33, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_5 :
    lm6LoAR20_odBoxOk 0 ⟨33, 35, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_6 :
    lm6LoAR20_odBoxOk 0 ⟨35, 37, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_7 :
    lm6LoAR20_odBoxOk 0 ⟨37, 41, 8, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_8 :
    lm6LoAR20_odBoxOk 0 ⟨41, 45, 8, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_9 :
    lm6LoAR20_odBoxOk 0 ⟨45, 49, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_10 :
    lm6LoAR20_odBoxOk 0 ⟨49, 53, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_11 :
    lm6LoAR20_odBoxOk 0 ⟨53, 57, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_12 :
    lm6LoAR20_odBoxOk 0 ⟨57, 65, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_13 :
    lm6LoAR20_odBoxOk 0 ⟨65, 73, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_14 :
    lm6LoAR20_odBoxOk 0 ⟨73, 81, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_15 :
    lm6LoAR20_odBoxOk 0 ⟨81, 89, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_16 :
    lm6LoAR20_odBoxOk 0 ⟨89, 97, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_17 :
    lm6LoAR20_odBoxOk 0 ⟨97, 113, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_18 :
    lm6LoAR20_odBoxOk 0 ⟨113, 129, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_19 :
    lm6LoAR20_odBoxOk 0 ⟨258, 289, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od0_20 :
    lm6LoAR20_odBoxOk 0 ⟨289, 320, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAR20_od0_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_pPos lm6LoAR20_pNeg
      lm6LoAR20_pPosCol lm6LoAR20_pNegCol 1029 1034 1040 1070 2000 0
      20 1 3 1 lm6LoAR20_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od0_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR20_od1_0 :
    lm6LoAR20_odBoxOk 1 ⟨16, 17, 8, 18, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_1 :
    lm6LoAR20_odBoxOk 1 ⟨17, 18, 8, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_2 :
    lm6LoAR20_odBoxOk 1 ⟨18, 19, 8, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_3 :
    lm6LoAR20_odBoxOk 1 ⟨19, 20, 8, 18, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_4 :
    lm6LoAR20_odBoxOk 1 ⟨40, 41, 16, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_5 :
    lm6LoAR20_odBoxOk 1 ⟨41, 42, 16, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_6 :
    lm6LoAR20_odBoxOk 1 ⟨42, 43, 16, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_7 :
    lm6LoAR20_odBoxOk 1 ⟨43, 44, 16, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_8 :
    lm6LoAR20_odBoxOk 1 ⟨44, 45, 16, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_9 :
    lm6LoAR20_odBoxOk 1 ⟨45, 46, 16, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_10 :
    lm6LoAR20_odBoxOk 1 ⟨46, 47, 16, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_11 :
    lm6LoAR20_odBoxOk 1 ⟨47, 49, 16, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_12 :
    lm6LoAR20_odBoxOk 1 ⟨49, 51, 16, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_13 :
    lm6LoAR20_odBoxOk 1 ⟨51, 53, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_14 :
    lm6LoAR20_odBoxOk 1 ⟨53, 55, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_15 :
    lm6LoAR20_odBoxOk 1 ⟨55, 57, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_16 :
    lm6LoAR20_odBoxOk 1 ⟨57, 61, 16, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_17 :
    lm6LoAR20_odBoxOk 1 ⟨61, 65, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_18 :
    lm6LoAR20_odBoxOk 1 ⟨65, 69, 16, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_19 :
    lm6LoAR20_odBoxOk 1 ⟨69, 73, 16, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_20 :
    lm6LoAR20_odBoxOk 1 ⟨73, 77, 16, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_21 :
    lm6LoAR20_odBoxOk 1 ⟨77, 85, 16, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_22 :
    lm6LoAR20_odBoxOk 1 ⟨85, 93, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_23 :
    lm6LoAR20_odBoxOk 1 ⟨93, 101, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_24 :
    lm6LoAR20_odBoxOk 1 ⟨101, 109, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_25 :
    lm6LoAR20_odBoxOk 1 ⟨109, 117, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_26 :
    lm6LoAR20_odBoxOk 1 ⟨117, 133, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_27 :
    lm6LoAR20_odBoxOk 1 ⟨133, 149, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_28 :
    lm6LoAR20_odBoxOk 1 ⟨149, 165, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_29 :
    lm6LoAR20_odBoxOk 1 ⟨165, 181, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_30 :
    lm6LoAR20_odBoxOk 1 ⟨181, 197, 16, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_31 :
    lm6LoAR20_odBoxOk 1 ⟨197, 213, 16, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_32 :
    lm6LoAR20_odBoxOk 1 ⟨213, 245, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_33 :
    lm6LoAR20_odBoxOk 1 ⟨245, 277, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od1_34 :
    lm6LoAR20_odBoxOk 1 ⟨277, 320, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAR20_od1_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_pPos lm6LoAR20_pNeg
      lm6LoAR20_pPosCol lm6LoAR20_pNegCol 1029 1034 1040 1070 2000 1
      20 1 2 1 lm6LoAR20_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od1_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR20_od2_0 :
    lm6LoAR20_odBoxOk 2 ⟨96, 97, 32, 17, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_1 :
    lm6LoAR20_odBoxOk 2 ⟨97, 99, 32, 17, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_2 :
    lm6LoAR20_odBoxOk 2 ⟨99, 103, 32, 17, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_3 :
    lm6LoAR20_odBoxOk 2 ⟨103, 111, 32, 17, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_4 :
    lm6LoAR20_odBoxOk 2 ⟨111, 119, 32, 17, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_5 :
    lm6LoAR20_odBoxOk 2 ⟨119, 127, 32, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_6 :
    lm6LoAR20_odBoxOk 2 ⟨127, 135, 32, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_7 :
    lm6LoAR20_odBoxOk 2 ⟨135, 143, 32, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_8 :
    lm6LoAR20_odBoxOk 2 ⟨143, 151, 32, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_9 :
    lm6LoAR20_odBoxOk 2 ⟨151, 167, 32, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_10 :
    lm6LoAR20_odBoxOk 2 ⟨167, 183, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_11 :
    lm6LoAR20_odBoxOk 2 ⟨183, 199, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_12 :
    lm6LoAR20_odBoxOk 2 ⟨199, 215, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_13 :
    lm6LoAR20_odBoxOk 2 ⟨215, 231, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_14 :
    lm6LoAR20_odBoxOk 2 ⟨231, 263, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_15 :
    lm6LoAR20_odBoxOk 2 ⟨263, 295, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_16 :
    lm6LoAR20_odBoxOk 2 ⟨295, 327, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_17 :
    lm6LoAR20_odBoxOk 2 ⟨327, 359, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_18 :
    lm6LoAR20_odBoxOk 2 ⟨359, 391, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_19 :
    lm6LoAR20_odBoxOk 2 ⟨391, 455, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_20 :
    lm6LoAR20_odBoxOk 2 ⟨455, 519, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_21 :
    lm6LoAR20_odBoxOk 2 ⟨1038, 1159, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_od2_22 :
    lm6LoAR20_odBoxOk 2 ⟨1159, 1280, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAR20_od2_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_pPos lm6LoAR20_pNeg
      lm6LoAR20_pPosCol lm6LoAR20_pNegCol 1029 1034 1040 1070 2000 2
      20 1 3 1 lm6LoAR20_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_od2_22 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
