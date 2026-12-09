/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5145, 0.5170] x [1.0375, 1.0500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..4]` for `lm6HiA12bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA12bb_od0_0 :
    lm6HiA12bb_odBoxOk 0 ⟨96, 97, 32, 37, 14, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_1 :
    lm6HiA12bb_odBoxOk 0 ⟨97, 99, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_2 :
    lm6HiA12bb_odBoxOk 0 ⟨99, 103, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_3 :
    lm6HiA12bb_odBoxOk 0 ⟨103, 111, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_4 :
    lm6HiA12bb_odBoxOk 0 ⟨111, 119, 32, 37, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_5 :
    lm6HiA12bb_odBoxOk 0 ⟨119, 127, 32, 37, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_6 :
    lm6HiA12bb_odBoxOk 0 ⟨127, 143, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_7 :
    lm6HiA12bb_odBoxOk 0 ⟨143, 159, 32, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_8 :
    lm6HiA12bb_odBoxOk 0 ⟨159, 175, 32, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_9 :
    lm6HiA12bb_odBoxOk 0 ⟨175, 191, 32, 35, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_10 :
    lm6HiA12bb_odBoxOk 0 ⟨191, 223, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_11 :
    lm6HiA12bb_odBoxOk 0 ⟨223, 255, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_12 :
    lm6HiA12bb_odBoxOk 0 ⟨255, 287, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_13 :
    lm6HiA12bb_odBoxOk 0 ⟨287, 319, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_14 :
    lm6HiA12bb_odBoxOk 0 ⟨319, 351, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_15 :
    lm6HiA12bb_odBoxOk 0 ⟨351, 383, 32, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_16 :
    lm6HiA12bb_odBoxOk 0 ⟨383, 447, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_17 :
    lm6HiA12bb_odBoxOk 0 ⟨447, 511, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_18 :
    lm6HiA12bb_odBoxOk 0 ⟨511, 575, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_19 :
    lm6HiA12bb_odBoxOk 0 ⟨575, 639, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_20 :
    lm6HiA12bb_odBoxOk 0 ⟨639, 703, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_21 :
    lm6HiA12bb_odBoxOk 0 ⟨703, 767, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_22 :
    lm6HiA12bb_odBoxOk 0 ⟨767, 895, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_23 :
    lm6HiA12bb_odBoxOk 0 ⟨895, 1023, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_24 :
    lm6HiA12bb_odBoxOk 0 ⟨1023, 1151, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_25 :
    lm6HiA12bb_odBoxOk 0 ⟨1151, 1279, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od0_26 :
    lm6HiA12bb_odBoxOk 0 ⟨1279, 1280, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 0
      40 1 3 1 lm6HiA12bb_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od0_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od1_0 :
    lm6HiA12bb_odBoxOk 1 ⟨128, 129, 64, 38, 17, 5, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_1 :
    lm6HiA12bb_odBoxOk 1 ⟨129, 131, 64, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_2 :
    lm6HiA12bb_odBoxOk 1 ⟨131, 135, 64, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_3 :
    lm6HiA12bb_odBoxOk 1 ⟨135, 139, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_4 :
    lm6HiA12bb_odBoxOk 1 ⟨139, 143, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_5 :
    lm6HiA12bb_odBoxOk 1 ⟨143, 151, 64, 38, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_6 :
    lm6HiA12bb_odBoxOk 1 ⟨151, 159, 64, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_7 :
    lm6HiA12bb_odBoxOk 1 ⟨159, 167, 64, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_8 :
    lm6HiA12bb_odBoxOk 1 ⟨167, 175, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_9 :
    lm6HiA12bb_odBoxOk 1 ⟨175, 183, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_10 :
    lm6HiA12bb_odBoxOk 1 ⟨183, 191, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_11 :
    lm6HiA12bb_odBoxOk 1 ⟨191, 199, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_12 :
    lm6HiA12bb_odBoxOk 1 ⟨199, 215, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_13 :
    lm6HiA12bb_odBoxOk 1 ⟨215, 231, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_14 :
    lm6HiA12bb_odBoxOk 1 ⟨231, 247, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_15 :
    lm6HiA12bb_odBoxOk 1 ⟨247, 263, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_16 :
    lm6HiA12bb_odBoxOk 1 ⟨263, 295, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_17 :
    lm6HiA12bb_odBoxOk 1 ⟨295, 327, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_18 :
    lm6HiA12bb_odBoxOk 1 ⟨327, 359, 64, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_19 :
    lm6HiA12bb_odBoxOk 1 ⟨359, 391, 64, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_20 :
    lm6HiA12bb_odBoxOk 1 ⟨391, 455, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_21 :
    lm6HiA12bb_odBoxOk 1 ⟨455, 519, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_22 :
    lm6HiA12bb_odBoxOk 1 ⟨519, 583, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_23 :
    lm6HiA12bb_odBoxOk 1 ⟨583, 647, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_24 :
    lm6HiA12bb_odBoxOk 1 ⟨647, 711, 64, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_25 :
    lm6HiA12bb_odBoxOk 1 ⟨711, 839, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_26 :
    lm6HiA12bb_odBoxOk 1 ⟨839, 967, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_27 :
    lm6HiA12bb_odBoxOk 1 ⟨967, 1095, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_28 :
    lm6HiA12bb_odBoxOk 1 ⟨1095, 1223, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_29 :
    lm6HiA12bb_odBoxOk 1 ⟨1223, 1351, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_30 :
    lm6HiA12bb_odBoxOk 1 ⟨1351, 1479, 64, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_31 :
    lm6HiA12bb_odBoxOk 1 ⟨1479, 1735, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_32 :
    lm6HiA12bb_odBoxOk 1 ⟨1735, 1991, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_33 :
    lm6HiA12bb_odBoxOk 1 ⟨1991, 2247, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_34 :
    lm6HiA12bb_odBoxOk 1 ⟨2247, 2503, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od1_35 :
    lm6HiA12bb_odBoxOk 1 ⟨2503, 2560, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 1
      40 1 2 1 lm6HiA12bb_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od1_35 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od2_0 :
    lm6HiA12bb_odBoxOk 2 ⟨24, 25, 8, 37, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_1 :
    lm6HiA12bb_odBoxOk 2 ⟨100, 101, 32, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_2 :
    lm6HiA12bb_odBoxOk 2 ⟨101, 102, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_3 :
    lm6HiA12bb_odBoxOk 2 ⟨204, 205, 64, 37, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_4 :
    lm6HiA12bb_odBoxOk 2 ⟨205, 206, 64, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_5 :
    lm6HiA12bb_odBoxOk 2 ⟨103, 104, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_6 :
    lm6HiA12bb_odBoxOk 2 ⟨52, 53, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_7 :
    lm6HiA12bb_odBoxOk 2 ⟨53, 55, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_8 :
    lm6HiA12bb_odBoxOk 2 ⟨55, 59, 16, 37, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_9 :
    lm6HiA12bb_odBoxOk 2 ⟨59, 63, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_10 :
    lm6HiA12bb_odBoxOk 2 ⟨63, 67, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_11 :
    lm6HiA12bb_odBoxOk 2 ⟨67, 71, 16, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_12 :
    lm6HiA12bb_odBoxOk 2 ⟨71, 79, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_13 :
    lm6HiA12bb_odBoxOk 2 ⟨79, 87, 16, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_14 :
    lm6HiA12bb_odBoxOk 2 ⟨87, 95, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_15 :
    lm6HiA12bb_odBoxOk 2 ⟨95, 103, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_16 :
    lm6HiA12bb_odBoxOk 2 ⟨103, 119, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_17 :
    lm6HiA12bb_odBoxOk 2 ⟨119, 135, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_18 :
    lm6HiA12bb_odBoxOk 2 ⟨135, 151, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_19 :
    lm6HiA12bb_odBoxOk 2 ⟨151, 167, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_20 :
    lm6HiA12bb_odBoxOk 2 ⟨167, 183, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_21 :
    lm6HiA12bb_odBoxOk 2 ⟨183, 199, 16, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_22 :
    lm6HiA12bb_odBoxOk 2 ⟨199, 231, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_23 :
    lm6HiA12bb_odBoxOk 2 ⟨231, 263, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_24 :
    lm6HiA12bb_odBoxOk 2 ⟨263, 295, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_25 :
    lm6HiA12bb_odBoxOk 2 ⟨295, 327, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_26 :
    lm6HiA12bb_odBoxOk 2 ⟨327, 359, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_27 :
    lm6HiA12bb_odBoxOk 2 ⟨359, 391, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_28 :
    lm6HiA12bb_odBoxOk 2 ⟨391, 455, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_29 :
    lm6HiA12bb_odBoxOk 2 ⟨455, 519, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_30 :
    lm6HiA12bb_odBoxOk 2 ⟨519, 583, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od2_31 :
    lm6HiA12bb_odBoxOk 2 ⟨583, 640, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 2
      40 1 3 1 lm6HiA12bb_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od2_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od3_0 :
    lm6HiA12bb_odBoxOk 3 ⟨16, 17, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_1 :
    lm6HiA12bb_odBoxOk 3 ⟨17, 18, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_2 :
    lm6HiA12bb_odBoxOk 3 ⟨36, 37, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_3 :
    lm6HiA12bb_odBoxOk 3 ⟨37, 38, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_4 :
    lm6HiA12bb_odBoxOk 3 ⟨19, 20, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_5 :
    lm6HiA12bb_odBoxOk 3 ⟨20, 21, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_6 :
    lm6HiA12bb_odBoxOk 3 ⟨21, 22, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_7 :
    lm6HiA12bb_odBoxOk 3 ⟨11, 12, 2, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_8 :
    lm6HiA12bb_odBoxOk 3 ⟨12, 13, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_9 :
    lm6HiA12bb_odBoxOk 3 ⟨13, 14, 2, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_10 :
    lm6HiA12bb_odBoxOk 3 ⟨14, 15, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_11 :
    lm6HiA12bb_odBoxOk 3 ⟨15, 17, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_12 :
    lm6HiA12bb_odBoxOk 3 ⟨17, 19, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_13 :
    lm6HiA12bb_odBoxOk 3 ⟨19, 21, 2, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_14 :
    lm6HiA12bb_odBoxOk 3 ⟨21, 23, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_15 :
    lm6HiA12bb_odBoxOk 3 ⟨23, 27, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_16 :
    lm6HiA12bb_odBoxOk 3 ⟨27, 31, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_17 :
    lm6HiA12bb_odBoxOk 3 ⟨31, 35, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_18 :
    lm6HiA12bb_odBoxOk 3 ⟨35, 39, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_19 :
    lm6HiA12bb_odBoxOk 3 ⟨39, 43, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_20 :
    lm6HiA12bb_odBoxOk 3 ⟨43, 47, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_21 :
    lm6HiA12bb_odBoxOk 3 ⟨47, 55, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_22 :
    lm6HiA12bb_odBoxOk 3 ⟨55, 63, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_23 :
    lm6HiA12bb_odBoxOk 3 ⟨63, 71, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_24 :
    lm6HiA12bb_odBoxOk 3 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od3_25 :
    lm6HiA12bb_odBoxOk 3 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 3
      40 1 4 1 lm6HiA12bb_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od3_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od4_0 :
    lm6HiA12bb_odBoxOk 4 ⟨20, 21, 4, 35, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_1 :
    lm6HiA12bb_odBoxOk 4 ⟨21, 23, 4, 35, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_2 :
    lm6HiA12bb_odBoxOk 4 ⟨23, 25, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_3 :
    lm6HiA12bb_odBoxOk 4 ⟨25, 27, 4, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_4 :
    lm6HiA12bb_odBoxOk 4 ⟨27, 29, 4, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_5 :
    lm6HiA12bb_odBoxOk 4 ⟨29, 33, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_6 :
    lm6HiA12bb_odBoxOk 4 ⟨33, 37, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_7 :
    lm6HiA12bb_odBoxOk 4 ⟨37, 41, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_8 :
    lm6HiA12bb_odBoxOk 4 ⟨41, 45, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_9 :
    lm6HiA12bb_odBoxOk 4 ⟨45, 49, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_10 :
    lm6HiA12bb_odBoxOk 4 ⟨49, 53, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_11 :
    lm6HiA12bb_odBoxOk 4 ⟨53, 61, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_12 :
    lm6HiA12bb_odBoxOk 4 ⟨61, 69, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_13 :
    lm6HiA12bb_odBoxOk 4 ⟨69, 77, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_14 :
    lm6HiA12bb_odBoxOk 4 ⟨77, 85, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_15 :
    lm6HiA12bb_odBoxOk 4 ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_16 :
    lm6HiA12bb_odBoxOk 4 ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_17 :
    lm6HiA12bb_odBoxOk 4 ⟨101, 117, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_18 :
    lm6HiA12bb_odBoxOk 4 ⟨117, 133, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_19 :
    lm6HiA12bb_odBoxOk 4 ⟨133, 149, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od4_20 :
    lm6HiA12bb_odBoxOk 4 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 4
      40 1 5 1 lm6HiA12bb_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od4_20 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
