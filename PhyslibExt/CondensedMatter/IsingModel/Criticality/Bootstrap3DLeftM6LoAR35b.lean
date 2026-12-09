/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR35bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR35bEven

/-!
# Mixed Odd Continuum (Final) for `[0.5145, 0.5170] x [0.5425, 0.5500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..14]` for `lm6LoAR35b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAR35b_od0_0 :
    lm6LoAR35b_odBoxOk 0 ⟨12, 13, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_1 :
    lm6LoAR35b_odBoxOk 0 ⟨13, 14, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_2 :
    lm6LoAR35b_odBoxOk 0 ⟨14, 15, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_3 :
    lm6LoAR35b_odBoxOk 0 ⟨15, 16, 4, 13, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_4 :
    lm6LoAR35b_odBoxOk 0 ⟨16, 17, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_5 :
    lm6LoAR35b_odBoxOk 0 ⟨17, 18, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_6 :
    lm6LoAR35b_odBoxOk 0 ⟨18, 19, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_7 :
    lm6LoAR35b_odBoxOk 0 ⟨19, 20, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_8 :
    lm6LoAR35b_odBoxOk 0 ⟨10, 11, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_9 :
    lm6LoAR35b_odBoxOk 0 ⟨11, 12, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_10 :
    lm6LoAR35b_odBoxOk 0 ⟨12, 13, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_11 :
    lm6LoAR35b_odBoxOk 0 ⟨13, 14, 2, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_12 :
    lm6LoAR35b_odBoxOk 0 ⟨7, 8, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_13 :
    lm6LoAR35b_odBoxOk 0 ⟨8, 9, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_14 :
    lm6LoAR35b_odBoxOk 0 ⟨9, 10, 1, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_15 :
    lm6LoAR35b_odBoxOk 0 ⟨10, 11, 1, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_16 :
    lm6LoAR35b_odBoxOk 0 ⟨11, 13, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_17 :
    lm6LoAR35b_odBoxOk 0 ⟨26, 29, 2, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_18 :
    lm6LoAR35b_odBoxOk 0 ⟨29, 32, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 0
      16 1 3 1 lm6LoAR35b_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od0_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od1_0 :
    lm6LoAR35b_odBoxOk 1 ⟨16, 17, 8, 14, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_1 :
    lm6LoAR35b_odBoxOk 1 ⟨17, 18, 8, 14, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_2 :
    lm6LoAR35b_odBoxOk 1 ⟨18, 19, 8, 14, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_3 :
    lm6LoAR35b_odBoxOk 1 ⟨19, 20, 8, 14, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_4 :
    lm6LoAR35b_odBoxOk 1 ⟨20, 21, 8, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_5 :
    lm6LoAR35b_odBoxOk 1 ⟨21, 22, 8, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_6 :
    lm6LoAR35b_odBoxOk 1 ⟨22, 23, 8, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_7 :
    lm6LoAR35b_odBoxOk 1 ⟨23, 25, 8, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_8 :
    lm6LoAR35b_odBoxOk 1 ⟨25, 27, 8, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_9 :
    lm6LoAR35b_odBoxOk 1 ⟨27, 29, 8, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_10 :
    lm6LoAR35b_odBoxOk 1 ⟨29, 31, 8, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_11 :
    lm6LoAR35b_odBoxOk 1 ⟨31, 33, 8, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_12 :
    lm6LoAR35b_odBoxOk 1 ⟨33, 37, 8, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_13 :
    lm6LoAR35b_odBoxOk 1 ⟨37, 41, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_14 :
    lm6LoAR35b_odBoxOk 1 ⟨41, 45, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_15 :
    lm6LoAR35b_odBoxOk 1 ⟨45, 49, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_16 :
    lm6LoAR35b_odBoxOk 1 ⟨49, 57, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_17 :
    lm6LoAR35b_odBoxOk 1 ⟨57, 65, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_18 :
    lm6LoAR35b_odBoxOk 1 ⟨65, 73, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_19 :
    lm6LoAR35b_odBoxOk 1 ⟨73, 81, 8, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_20 :
    lm6LoAR35b_odBoxOk 1 ⟨81, 97, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_21 :
    lm6LoAR35b_odBoxOk 1 ⟨194, 225, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_22 :
    lm6LoAR35b_odBoxOk 1 ⟨225, 256, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 1
      16 1 2 1 lm6LoAR35b_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od1_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od2_0 :
    lm6LoAR35b_odBoxOk 2 ⟨384, 385, 128, 13, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_1 :
    lm6LoAR35b_odBoxOk 2 ⟨385, 387, 128, 13, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_2 :
    lm6LoAR35b_odBoxOk 2 ⟨387, 391, 128, 13, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_3 :
    lm6LoAR35b_odBoxOk 2 ⟨391, 399, 128, 13, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_4 :
    lm6LoAR35b_odBoxOk 2 ⟨399, 415, 128, 13, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_5 :
    lm6LoAR35b_odBoxOk 2 ⟨415, 447, 128, 13, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_6 :
    lm6LoAR35b_odBoxOk 2 ⟨447, 479, 128, 13, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_7 :
    lm6LoAR35b_odBoxOk 2 ⟨479, 511, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_8 :
    lm6LoAR35b_odBoxOk 2 ⟨511, 543, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_9 :
    lm6LoAR35b_odBoxOk 2 ⟨543, 575, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_10 :
    lm6LoAR35b_odBoxOk 2 ⟨575, 639, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_11 :
    lm6LoAR35b_odBoxOk 2 ⟨639, 703, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_12 :
    lm6LoAR35b_odBoxOk 2 ⟨703, 767, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_13 :
    lm6LoAR35b_odBoxOk 2 ⟨767, 831, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_14 :
    lm6LoAR35b_odBoxOk 2 ⟨831, 895, 128, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_15 :
    lm6LoAR35b_odBoxOk 2 ⟨895, 1023, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_16 :
    lm6LoAR35b_odBoxOk 2 ⟨1023, 1151, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_17 :
    lm6LoAR35b_odBoxOk 2 ⟨1151, 1279, 128, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_18 :
    lm6LoAR35b_odBoxOk 2 ⟨1279, 1407, 128, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_19 :
    lm6LoAR35b_odBoxOk 2 ⟨1407, 1663, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_20 :
    lm6LoAR35b_odBoxOk 2 ⟨3326, 3711, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_21 :
    lm6LoAR35b_odBoxOk 2 ⟨3711, 4096, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 2
      16 1 3 1 lm6LoAR35b_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od2_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od3_0 :
    lm6LoAR35b_odBoxOk 3 ⟨16, 17, 4, 12, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_1 :
    lm6LoAR35b_odBoxOk 3 ⟨17, 18, 4, 12, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_2 :
    lm6LoAR35b_odBoxOk 3 ⟨18, 19, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_3 :
    lm6LoAR35b_odBoxOk 3 ⟨19, 20, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_4 :
    lm6LoAR35b_odBoxOk 3 ⟨10, 11, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_5 :
    lm6LoAR35b_odBoxOk 3 ⟨11, 12, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_6 :
    lm6LoAR35b_odBoxOk 3 ⟨12, 13, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_7 :
    lm6LoAR35b_odBoxOk 3 ⟨13, 14, 2, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_8 :
    lm6LoAR35b_odBoxOk 3 ⟨7, 8, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_9 :
    lm6LoAR35b_odBoxOk 3 ⟨8, 9, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_10 :
    lm6LoAR35b_odBoxOk 3 ⟨9, 10, 1, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_11 :
    lm6LoAR35b_odBoxOk 3 ⟨10, 11, 1, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_12 :
    lm6LoAR35b_odBoxOk 3 ⟨11, 13, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_13 :
    lm6LoAR35b_odBoxOk 3 ⟨26, 29, 2, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_14 :
    lm6LoAR35b_odBoxOk 3 ⟨29, 32, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 3
      16 1 4 1 lm6LoAR35b_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od3_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od4_0 :
    lm6LoAR35b_odBoxOk 4 ⟨40, 41, 8, 11, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od4_1 :
    lm6LoAR35b_odBoxOk 4 ⟨41, 43, 8, 11, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od4_2 :
    lm6LoAR35b_odBoxOk 4 ⟨43, 47, 8, 11, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od4_3 :
    lm6LoAR35b_odBoxOk 4 ⟨47, 51, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od4_4 :
    lm6LoAR35b_odBoxOk 4 ⟨51, 55, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od4_5 :
    lm6LoAR35b_odBoxOk 4 ⟨55, 59, 8, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od4_6 :
    lm6LoAR35b_odBoxOk 4 ⟨59, 67, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od4_7 :
    lm6LoAR35b_odBoxOk 4 ⟨67, 75, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od4_8 :
    lm6LoAR35b_odBoxOk 4 ⟨75, 83, 8, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od4_9 :
    lm6LoAR35b_odBoxOk 4 ⟨83, 91, 8, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od4_10 :
    lm6LoAR35b_odBoxOk 4 ⟨91, 107, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od4_11 :
    lm6LoAR35b_odBoxOk 4 ⟨107, 128, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 4
      16 1 5 1 lm6LoAR35b_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od4_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od5_0 :
    lm6LoAR35b_odBoxOk 5 ⟨12, 13, 2, 10, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od5_1 :
    lm6LoAR35b_odBoxOk 5 ⟨13, 14, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od5_2 :
    lm6LoAR35b_odBoxOk 5 ⟨14, 15, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od5_3 :
    lm6LoAR35b_odBoxOk 5 ⟨15, 17, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od5_4 :
    lm6LoAR35b_odBoxOk 5 ⟨17, 19, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od5_5 :
    lm6LoAR35b_odBoxOk 5 ⟨19, 21, 2, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od5_6 :
    lm6LoAR35b_odBoxOk 5 ⟨21, 23, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od5_7 :
    lm6LoAR35b_odBoxOk 5 ⟨23, 27, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od5_8 :
    lm6LoAR35b_odBoxOk 5 ⟨27, 32, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 5
      16 1 6 1 lm6LoAR35b_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od5_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od6_0 :
    lm6LoAR35b_odBoxOk 6 ⟨14, 15, 2, 9, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od6_1 :
    lm6LoAR35b_odBoxOk 6 ⟨15, 16, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od6_2 :
    lm6LoAR35b_odBoxOk 6 ⟨16, 17, 2, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od6_3 :
    lm6LoAR35b_odBoxOk 6 ⟨17, 19, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od6_4 :
    lm6LoAR35b_odBoxOk 6 ⟨19, 21, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od6_5 :
    lm6LoAR35b_odBoxOk 6 ⟨21, 23, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od6_6 :
    lm6LoAR35b_odBoxOk 6 ⟨23, 27, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od6_7 :
    lm6LoAR35b_odBoxOk 6 ⟨27, 32, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 6
      16 1 7 1 lm6LoAR35b_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od6_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od7_0 :
    lm6LoAR35b_odBoxOk 7 ⟨16, 17, 2, 8, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od7_1 :
    lm6LoAR35b_odBoxOk 7 ⟨17, 18, 2, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od7_2 :
    lm6LoAR35b_odBoxOk 7 ⟨9, 10, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od7_3 :
    lm6LoAR35b_odBoxOk 7 ⟨10, 11, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od7_4 :
    lm6LoAR35b_odBoxOk 7 ⟨11, 12, 1, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od7_5 :
    lm6LoAR35b_odBoxOk 7 ⟨12, 14, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od7_6 :
    lm6LoAR35b_odBoxOk 7 ⟨14, 16, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 7
      16 1 8 1 lm6LoAR35b_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od7_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od8_0 :
    lm6LoAR35b_odBoxOk 8 ⟨18, 19, 2, 7, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od8_1 :
    lm6LoAR35b_odBoxOk 8 ⟨19, 20, 2, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od8_2 :
    lm6LoAR35b_odBoxOk 8 ⟨10, 11, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od8_3 :
    lm6LoAR35b_odBoxOk 8 ⟨11, 12, 1, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od8_4 :
    lm6LoAR35b_odBoxOk 8 ⟨12, 13, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od8_5 :
    lm6LoAR35b_odBoxOk 8 ⟨13, 15, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od8_6 :
    lm6LoAR35b_odBoxOk 8 ⟨15, 16, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 8
      16 1 9 1 lm6LoAR35b_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od8_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od9_0 :
    lm6LoAR35b_odBoxOk 9 ⟨20, 21, 2, 6, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od9_1 :
    lm6LoAR35b_odBoxOk 9 ⟨21, 22, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od9_2 :
    lm6LoAR35b_odBoxOk 9 ⟨11, 12, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od9_3 :
    lm6LoAR35b_odBoxOk 9 ⟨12, 13, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od9_4 :
    lm6LoAR35b_odBoxOk 9 ⟨13, 15, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od9_5 :
    lm6LoAR35b_odBoxOk 9 ⟨15, 16, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 9
      16 1 10 1 lm6LoAR35b_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od9_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od10_0 :
    lm6LoAR35b_odBoxOk 10 ⟨22, 23, 2, 5, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od10_1 :
    lm6LoAR35b_odBoxOk 10 ⟨23, 24, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od10_2 :
    lm6LoAR35b_odBoxOk 10 ⟨12, 13, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od10_3 :
    lm6LoAR35b_odBoxOk 10 ⟨13, 14, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od10_4 :
    lm6LoAR35b_odBoxOk 10 ⟨14, 16, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 10
      16 1 11 1 lm6LoAR35b_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od10_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od11_0 :
    lm6LoAR35b_odBoxOk 11 ⟨24, 25, 2, 4, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od11_1 :
    lm6LoAR35b_odBoxOk 11 ⟨25, 26, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od11_2 :
    lm6LoAR35b_odBoxOk 11 ⟨13, 14, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od11_3 :
    lm6LoAR35b_odBoxOk 11 ⟨14, 16, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 11
      16 1 12 1 lm6LoAR35b_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od11_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od12_0 :
    lm6LoAR35b_odBoxOk 12 ⟨26, 27, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od12_1 :
    lm6LoAR35b_odBoxOk 12 ⟨27, 28, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od12_2 :
    lm6LoAR35b_odBoxOk 12 ⟨14, 15, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od12_3 :
    lm6LoAR35b_odBoxOk 12 ⟨15, 16, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 12
      16 1 13 1 lm6LoAR35b_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od12_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od13_0 :
    lm6LoAR35b_odBoxOk 13 ⟨28, 29, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od13_1 :
    lm6LoAR35b_odBoxOk 13 ⟨29, 31, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od13_2 :
    lm6LoAR35b_odBoxOk 13 ⟨31, 32, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 13
      16 1 14 1 lm6LoAR35b_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od13_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_od14_0 :
    lm6LoAR35b_odBoxOk 14 ⟨30, 31, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od14_1 :
    lm6LoAR35b_odBoxOk 14 ⟨31, 32, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAR35b_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000 14
      16 1 15 1 lm6LoAR35b_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAR35b_od14_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAR35b_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm6LoAR35b_pPos lm6LoAR35b_pNeg
      lm6LoAR35b_pPosCol lm6LoAR35b_pNegCol 1029 1034 1085 1100 2000
      16 1 lm6LoAR35b_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm6LoAR35b_od0_ok
  | 1 => exact lm6LoAR35b_od1_ok
  | 2 => exact lm6LoAR35b_od2_ok
  | 3 => exact lm6LoAR35b_od3_ok
  | 4 => exact lm6LoAR35b_od4_ok
  | 5 => exact lm6LoAR35b_od5_ok
  | 6 => exact lm6LoAR35b_od6_ok
  | 7 => exact lm6LoAR35b_od7_ok
  | 8 => exact lm6LoAR35b_od8_ok
  | 9 => exact lm6LoAR35b_od9_ok
  | 10 => exact lm6LoAR35b_od10_ok
  | 11 => exact lm6LoAR35b_od11_ok
  | 12 => exact lm6LoAR35b_od12_ok
  | 13 => exact lm6LoAR35b_od13_ok
  | 14 => exact lm6LoAR35b_od14_ok
  | _ + 15 => simp [lm6LoAR35b_oddSpins] at hℓ

theorem lm6LoAR35b_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1029 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1034 : ℝ) / 2000)
    (he0 : (1085 : ℝ) / 2000 ≤ de) (he1 : de ≤ (1100 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm6LoAR35b_excluded_of_cont
    lm6LoAR35b_even_ok
    lm6LoAR35b_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
