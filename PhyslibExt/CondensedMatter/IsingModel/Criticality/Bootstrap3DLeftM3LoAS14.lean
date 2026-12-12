/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS14Core

/-!
# Mixed Odd Continuum (Final) for `[0.5090, 0.5120] x [0.5275, 0.5500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..10]` for `lm3LoAS14` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoAS14_od0_0 :
    lm3LoAS14_odBoxOk 0 ⟨12, 13, 4, 9, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_1 :
    lm3LoAS14_odBoxOk 0 ⟨13, 15, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_2 :
    lm3LoAS14_odBoxOk 0 ⟨15, 17, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_3 :
    lm3LoAS14_odBoxOk 0 ⟨17, 19, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_4 :
    lm3LoAS14_odBoxOk 0 ⟨19, 21, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_5 :
    lm3LoAS14_odBoxOk 0 ⟨21, 23, 4, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_6 :
    lm3LoAS14_odBoxOk 0 ⟨23, 25, 4, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_7 :
    lm3LoAS14_odBoxOk 0 ⟨25, 27, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_8 :
    lm3LoAS14_odBoxOk 0 ⟨27, 29, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_9 :
    lm3LoAS14_odBoxOk 0 ⟨29, 33, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_10 :
    lm3LoAS14_odBoxOk 0 ⟨33, 37, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_11 :
    lm3LoAS14_odBoxOk 0 ⟨37, 41, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_12 :
    lm3LoAS14_odBoxOk 0 ⟨41, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAS14_pPos lm3LoAS14_pNeg
      lm3LoAS14_pPosCol lm3LoAS14_pNegCol 1018 1024 1055 1100 2000 0
      12 1 3 1 lm3LoAS14_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od0_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAS14_od1_0 :
    lm3LoAS14_odBoxOk 1 ⟨16, 17, 8, 10, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_1 :
    lm3LoAS14_odBoxOk 1 ⟨17, 18, 8, 10, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_2 :
    lm3LoAS14_odBoxOk 1 ⟨18, 19, 8, 10, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_3 :
    lm3LoAS14_odBoxOk 1 ⟨19, 20, 8, 10, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_4 :
    lm3LoAS14_odBoxOk 1 ⟨20, 21, 8, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_5 :
    lm3LoAS14_odBoxOk 1 ⟨21, 22, 8, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_6 :
    lm3LoAS14_odBoxOk 1 ⟨22, 23, 8, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_7 :
    lm3LoAS14_odBoxOk 1 ⟨23, 25, 8, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_8 :
    lm3LoAS14_odBoxOk 1 ⟨25, 27, 8, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_9 :
    lm3LoAS14_odBoxOk 1 ⟨27, 29, 8, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_10 :
    lm3LoAS14_odBoxOk 1 ⟨29, 31, 8, 9, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_11 :
    lm3LoAS14_odBoxOk 1 ⟨31, 35, 8, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_12 :
    lm3LoAS14_odBoxOk 1 ⟨35, 39, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_13 :
    lm3LoAS14_odBoxOk 1 ⟨39, 43, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_14 :
    lm3LoAS14_odBoxOk 1 ⟨43, 47, 8, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_15 :
    lm3LoAS14_odBoxOk 1 ⟨47, 55, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_16 :
    lm3LoAS14_odBoxOk 1 ⟨55, 63, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_17 :
    lm3LoAS14_odBoxOk 1 ⟨63, 71, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_18 :
    lm3LoAS14_odBoxOk 1 ⟨71, 79, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_19 :
    lm3LoAS14_odBoxOk 1 ⟨79, 95, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_20 :
    lm3LoAS14_odBoxOk 1 ⟨95, 96, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAS14_pPos lm3LoAS14_pNeg
      lm3LoAS14_pPosCol lm3LoAS14_pNegCol 1018 1024 1055 1100 2000 1
      12 1 2 1 lm3LoAS14_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od1_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAS14_od2_0 :
    lm3LoAS14_odBoxOk 2 ⟨384, 385, 128, 11, 11, 5, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_1 :
    lm3LoAS14_odBoxOk 2 ⟨385, 387, 128, 9, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_2 :
    lm3LoAS14_odBoxOk 2 ⟨387, 391, 128, 9, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_3 :
    lm3LoAS14_odBoxOk 2 ⟨391, 399, 128, 9, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_4 :
    lm3LoAS14_odBoxOk 2 ⟨399, 415, 128, 9, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_5 :
    lm3LoAS14_odBoxOk 2 ⟨415, 447, 128, 9, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_6 :
    lm3LoAS14_odBoxOk 2 ⟨447, 479, 128, 9, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_7 :
    lm3LoAS14_odBoxOk 2 ⟨479, 511, 128, 9, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_8 :
    lm3LoAS14_odBoxOk 2 ⟨511, 575, 128, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_9 :
    lm3LoAS14_odBoxOk 2 ⟨575, 639, 128, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_10 :
    lm3LoAS14_odBoxOk 2 ⟨639, 703, 128, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_11 :
    lm3LoAS14_odBoxOk 2 ⟨703, 767, 128, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_12 :
    lm3LoAS14_odBoxOk 2 ⟨767, 831, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_13 :
    lm3LoAS14_odBoxOk 2 ⟨831, 895, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_14 :
    lm3LoAS14_odBoxOk 2 ⟨895, 1023, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_15 :
    lm3LoAS14_odBoxOk 2 ⟨1023, 1151, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_16 :
    lm3LoAS14_odBoxOk 2 ⟨1151, 1279, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_17 :
    lm3LoAS14_odBoxOk 2 ⟨1279, 1407, 128, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_18 :
    lm3LoAS14_odBoxOk 2 ⟨1407, 1536, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAS14_pPos lm3LoAS14_pNeg
      lm3LoAS14_pPosCol lm3LoAS14_pNegCol 1018 1024 1055 1100 2000 2
      12 1 3 1 lm3LoAS14_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od2_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAS14_od3_0 :
    lm3LoAS14_odBoxOk 3 ⟨16, 17, 4, 8, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od3_1 :
    lm3LoAS14_odBoxOk 3 ⟨17, 18, 4, 8, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od3_2 :
    lm3LoAS14_odBoxOk 3 ⟨18, 19, 4, 8, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od3_3 :
    lm3LoAS14_odBoxOk 3 ⟨19, 21, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od3_4 :
    lm3LoAS14_odBoxOk 3 ⟨21, 23, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od3_5 :
    lm3LoAS14_odBoxOk 3 ⟨23, 25, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od3_6 :
    lm3LoAS14_odBoxOk 3 ⟨25, 29, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od3_7 :
    lm3LoAS14_odBoxOk 3 ⟨29, 33, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od3_8 :
    lm3LoAS14_odBoxOk 3 ⟨33, 37, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od3_9 :
    lm3LoAS14_odBoxOk 3 ⟨37, 41, 4, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od3_10 :
    lm3LoAS14_odBoxOk 3 ⟨41, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAS14_pPos lm3LoAS14_pNeg
      lm3LoAS14_pPosCol lm3LoAS14_pNegCol 1018 1024 1055 1100 2000 3
      12 1 4 1 lm3LoAS14_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od3_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAS14_od4_0 :
    lm3LoAS14_odBoxOk 4 ⟨20, 21, 4, 7, 4, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od4_1 :
    lm3LoAS14_odBoxOk 4 ⟨21, 23, 4, 7, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od4_2 :
    lm3LoAS14_odBoxOk 4 ⟨23, 25, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od4_3 :
    lm3LoAS14_odBoxOk 4 ⟨25, 27, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od4_4 :
    lm3LoAS14_odBoxOk 4 ⟨27, 29, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od4_5 :
    lm3LoAS14_odBoxOk 4 ⟨29, 33, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od4_6 :
    lm3LoAS14_odBoxOk 4 ⟨33, 37, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od4_7 :
    lm3LoAS14_odBoxOk 4 ⟨37, 41, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od4_8 :
    lm3LoAS14_odBoxOk 4 ⟨41, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAS14_pPos lm3LoAS14_pNeg
      lm3LoAS14_pPosCol lm3LoAS14_pNegCol 1018 1024 1055 1100 2000 4
      12 1 5 1 lm3LoAS14_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od4_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAS14_od5_0 :
    lm3LoAS14_odBoxOk 5 ⟨12, 13, 2, 6, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od5_1 :
    lm3LoAS14_odBoxOk 5 ⟨13, 14, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od5_2 :
    lm3LoAS14_odBoxOk 5 ⟨14, 15, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od5_3 :
    lm3LoAS14_odBoxOk 5 ⟨15, 17, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od5_4 :
    lm3LoAS14_odBoxOk 5 ⟨17, 19, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od5_5 :
    lm3LoAS14_odBoxOk 5 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od5_6 :
    lm3LoAS14_odBoxOk 5 ⟨21, 24, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAS14_pPos lm3LoAS14_pNeg
      lm3LoAS14_pPosCol lm3LoAS14_pNegCol 1018 1024 1055 1100 2000 5
      12 1 6 1 lm3LoAS14_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od5_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAS14_od6_0 :
    lm3LoAS14_odBoxOk 6 ⟨14, 15, 2, 5, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od6_1 :
    lm3LoAS14_odBoxOk 6 ⟨15, 16, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od6_2 :
    lm3LoAS14_odBoxOk 6 ⟨8, 9, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od6_3 :
    lm3LoAS14_odBoxOk 6 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od6_4 :
    lm3LoAS14_odBoxOk 6 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od6_5 :
    lm3LoAS14_odBoxOk 6 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAS14_pPos lm3LoAS14_pNeg
      lm3LoAS14_pPosCol lm3LoAS14_pNegCol 1018 1024 1055 1100 2000 6
      12 1 7 1 lm3LoAS14_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od6_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAS14_od7_0 :
    lm3LoAS14_odBoxOk 7 ⟨16, 17, 2, 4, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od7_1 :
    lm3LoAS14_odBoxOk 7 ⟨17, 18, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od7_2 :
    lm3LoAS14_odBoxOk 7 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od7_3 :
    lm3LoAS14_odBoxOk 7 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od7_4 :
    lm3LoAS14_odBoxOk 7 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAS14_pPos lm3LoAS14_pNeg
      lm3LoAS14_pPosCol lm3LoAS14_pNegCol 1018 1024 1055 1100 2000 7
      12 1 8 1 lm3LoAS14_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od7_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAS14_od8_0 :
    lm3LoAS14_odBoxOk 8 ⟨18, 19, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od8_1 :
    lm3LoAS14_odBoxOk 8 ⟨19, 20, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od8_2 :
    lm3LoAS14_odBoxOk 8 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od8_3 :
    lm3LoAS14_odBoxOk 8 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAS14_pPos lm3LoAS14_pNeg
      lm3LoAS14_pPosCol lm3LoAS14_pNegCol 1018 1024 1055 1100 2000 8
      12 1 9 1 lm3LoAS14_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od8_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAS14_od9_0 :
    lm3LoAS14_odBoxOk 9 ⟨20, 21, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od9_1 :
    lm3LoAS14_odBoxOk 9 ⟨21, 22, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od9_2 :
    lm3LoAS14_odBoxOk 9 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAS14_pPos lm3LoAS14_pNeg
      lm3LoAS14_pPosCol lm3LoAS14_pNegCol 1018 1024 1055 1100 2000 9
      12 1 10 1 lm3LoAS14_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od9_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAS14_od10_0 :
    lm3LoAS14_odBoxOk 10 ⟨22, 23, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od10_1 :
    lm3LoAS14_odBoxOk 10 ⟨23, 24, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAS14_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAS14_pPos lm3LoAS14_pNeg
      lm3LoAS14_pPosCol lm3LoAS14_pNegCol 1018 1024 1055 1100 2000 10
      12 1 11 1 lm3LoAS14_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAS14_od10_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAS14_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm3LoAS14_pPos lm3LoAS14_pNeg
      lm3LoAS14_pPosCol lm3LoAS14_pNegCol 1018 1024 1055 1100 2000
      12 1 lm3LoAS14_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm3LoAS14_od0_ok
  | 1 => exact lm3LoAS14_od1_ok
  | 2 => exact lm3LoAS14_od2_ok
  | 3 => exact lm3LoAS14_od3_ok
  | 4 => exact lm3LoAS14_od4_ok
  | 5 => exact lm3LoAS14_od5_ok
  | 6 => exact lm3LoAS14_od6_ok
  | 7 => exact lm3LoAS14_od7_ok
  | 8 => exact lm3LoAS14_od8_ok
  | 9 => exact lm3LoAS14_od9_ok
  | 10 => exact lm3LoAS14_od10_ok
  | _ + 11 => simp [lm3LoAS14_oddSpins] at hℓ

theorem lm3LoAS14_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1018 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1024 : ℝ) / 2000)
    (he0 : (1055 : ℝ) / 2000 ≤ de) (he1 : de ≤ (1100 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm3LoAS14_excluded_of_odd lm3LoAS14_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
