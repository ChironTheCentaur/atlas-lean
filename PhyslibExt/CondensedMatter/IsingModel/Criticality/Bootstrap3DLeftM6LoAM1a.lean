/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM1aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM1aIso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM1aEven

/-!
# Mixed Odd Continuum (Final) for `[0.5145, 0.5170] x [0.5500, 0.5875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..14]` for `lm6LoAM1a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAM1a_od0_0 :
    lm6LoAM1a_odBoxOk 0 ⟨12, 13, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_1 :
    lm6LoAM1a_odBoxOk 0 ⟨13, 14, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_2 :
    lm6LoAM1a_odBoxOk 0 ⟨14, 15, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_3 :
    lm6LoAM1a_odBoxOk 0 ⟨15, 16, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_4 :
    lm6LoAM1a_odBoxOk 0 ⟨16, 17, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_5 :
    lm6LoAM1a_odBoxOk 0 ⟨17, 18, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_6 :
    lm6LoAM1a_odBoxOk 0 ⟨18, 19, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_7 :
    lm6LoAM1a_odBoxOk 0 ⟨19, 20, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_8 :
    lm6LoAM1a_odBoxOk 0 ⟨20, 21, 4, 11, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_9 :
    lm6LoAM1a_odBoxOk 0 ⟨21, 23, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_10 :
    lm6LoAM1a_odBoxOk 0 ⟨23, 25, 4, 11, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_11 :
    lm6LoAM1a_odBoxOk 0 ⟨25, 27, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_12 :
    lm6LoAM1a_odBoxOk 0 ⟨27, 29, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_13 :
    lm6LoAM1a_odBoxOk 0 ⟨29, 33, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_14 :
    lm6LoAM1a_odBoxOk 0 ⟨33, 37, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_15 :
    lm6LoAM1a_odBoxOk 0 ⟨37, 41, 4, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_16 :
    lm6LoAM1a_odBoxOk 0 ⟨41, 45, 4, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_17 :
    lm6LoAM1a_odBoxOk 0 ⟨45, 53, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_18 :
    lm6LoAM1a_odBoxOk 0 ⟨106, 117, 8, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_19 :
    lm6LoAM1a_odBoxOk 0 ⟨117, 128, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 0
      16 1 3 1 lm6LoAM1a_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od0_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od1_0 :
    lm6LoAM1a_odBoxOk 1 ⟨16, 17, 8, 14, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_1 :
    lm6LoAM1a_odBoxOk 1 ⟨17, 18, 8, 14, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_2 :
    lm6LoAM1a_odBoxOk 1 ⟨18, 19, 8, 14, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_3 :
    lm6LoAM1a_odBoxOk 1 ⟨19, 20, 8, 14, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_4 :
    lm6LoAM1a_odBoxOk 1 ⟨20, 21, 8, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_5 :
    lm6LoAM1a_odBoxOk 1 ⟨21, 22, 8, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_6 :
    lm6LoAM1a_odBoxOk 1 ⟨22, 23, 8, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_7 :
    lm6LoAM1a_odBoxOk 1 ⟨23, 24, 8, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_8 :
    lm6LoAM1a_odBoxOk 1 ⟨12, 13, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_9 :
    lm6LoAM1a_odBoxOk 1 ⟨13, 14, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_10 :
    lm6LoAM1a_odBoxOk 1 ⟨14, 15, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_11 :
    lm6LoAM1a_odBoxOk 1 ⟨15, 16, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_12 :
    lm6LoAM1a_odBoxOk 1 ⟨16, 17, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_13 :
    lm6LoAM1a_odBoxOk 1 ⟨17, 19, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_14 :
    lm6LoAM1a_odBoxOk 1 ⟨19, 21, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_15 :
    lm6LoAM1a_odBoxOk 1 ⟨21, 23, 4, 11, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_16 :
    lm6LoAM1a_odBoxOk 1 ⟨23, 25, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_17 :
    lm6LoAM1a_odBoxOk 1 ⟨25, 29, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_18 :
    lm6LoAM1a_odBoxOk 1 ⟨29, 33, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_19 :
    lm6LoAM1a_odBoxOk 1 ⟨33, 37, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_20 :
    lm6LoAM1a_odBoxOk 1 ⟨37, 41, 4, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_21 :
    lm6LoAM1a_odBoxOk 1 ⟨41, 49, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_22 :
    lm6LoAM1a_odBoxOk 1 ⟨98, 113, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_23 :
    lm6LoAM1a_odBoxOk 1 ⟨113, 128, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 1
      16 1 2 1 lm6LoAM1a_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od1_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od2_0 :
    lm6LoAM1a_odBoxOk 2 ⟨384, 385, 128, 13, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_1 :
    lm6LoAM1a_odBoxOk 2 ⟨770, 771, 256, 19, 9, 5, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_2 :
    lm6LoAM1a_odBoxOk 2 ⟨771, 773, 256, 13, 9, 5, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_3 :
    lm6LoAM1a_odBoxOk 2 ⟨773, 777, 256, 13, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_4 :
    lm6LoAM1a_odBoxOk 2 ⟨777, 785, 256, 13, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_5 :
    lm6LoAM1a_odBoxOk 2 ⟨785, 801, 256, 13, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_6 :
    lm6LoAM1a_odBoxOk 2 ⟨801, 833, 256, 13, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_7 :
    lm6LoAM1a_odBoxOk 2 ⟨833, 897, 256, 13, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_8 :
    lm6LoAM1a_odBoxOk 2 ⟨897, 961, 256, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_9 :
    lm6LoAM1a_odBoxOk 2 ⟨961, 1025, 256, 13, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_10 :
    lm6LoAM1a_odBoxOk 2 ⟨1025, 1089, 256, 12, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_11 :
    lm6LoAM1a_odBoxOk 2 ⟨1089, 1153, 256, 12, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_12 :
    lm6LoAM1a_odBoxOk 2 ⟨1153, 1281, 256, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_13 :
    lm6LoAM1a_odBoxOk 2 ⟨1281, 1409, 256, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_14 :
    lm6LoAM1a_odBoxOk 2 ⟨1409, 1537, 256, 11, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_15 :
    lm6LoAM1a_odBoxOk 2 ⟨1537, 1665, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_16 :
    lm6LoAM1a_odBoxOk 2 ⟨1665, 1793, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_17 :
    lm6LoAM1a_odBoxOk 2 ⟨1793, 2049, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_18 :
    lm6LoAM1a_odBoxOk 2 ⟨2049, 2305, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_19 :
    lm6LoAM1a_odBoxOk 2 ⟨2305, 2561, 256, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_20 :
    lm6LoAM1a_odBoxOk 2 ⟨2561, 2817, 256, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_21 :
    lm6LoAM1a_odBoxOk 2 ⟨2817, 3329, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_22 :
    lm6LoAM1a_odBoxOk 2 ⟨6658, 7425, 512, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_23 :
    lm6LoAM1a_odBoxOk 2 ⟨7425, 8192, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 2
      16 1 3 1 lm6LoAM1a_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od2_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od3_0 :
    lm6LoAM1a_odBoxOk 3 ⟨32, 33, 8, 12, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_1 :
    lm6LoAM1a_odBoxOk 3 ⟨33, 35, 8, 12, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_2 :
    lm6LoAM1a_odBoxOk 3 ⟨35, 37, 8, 12, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_3 :
    lm6LoAM1a_odBoxOk 3 ⟨37, 39, 8, 12, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_4 :
    lm6LoAM1a_odBoxOk 3 ⟨39, 43, 8, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_5 :
    lm6LoAM1a_odBoxOk 3 ⟨43, 47, 8, 11, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_6 :
    lm6LoAM1a_odBoxOk 3 ⟨47, 51, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_7 :
    lm6LoAM1a_odBoxOk 3 ⟨51, 55, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_8 :
    lm6LoAM1a_odBoxOk 3 ⟨55, 63, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_9 :
    lm6LoAM1a_odBoxOk 3 ⟨63, 71, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_10 :
    lm6LoAM1a_odBoxOk 3 ⟨71, 79, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_11 :
    lm6LoAM1a_odBoxOk 3 ⟨79, 87, 8, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_12 :
    lm6LoAM1a_odBoxOk 3 ⟨87, 103, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_13 :
    lm6LoAM1a_odBoxOk 3 ⟨206, 231, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_14 :
    lm6LoAM1a_odBoxOk 3 ⟨231, 256, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 3
      16 1 4 1 lm6LoAM1a_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od3_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od4_0 :
    lm6LoAM1a_odBoxOk 4 ⟨80, 81, 16, 11, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_1 :
    lm6LoAM1a_odBoxOk 4 ⟨81, 83, 16, 11, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_2 :
    lm6LoAM1a_odBoxOk 4 ⟨83, 87, 16, 11, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_3 :
    lm6LoAM1a_odBoxOk 4 ⟨87, 95, 16, 11, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_4 :
    lm6LoAM1a_odBoxOk 4 ⟨95, 103, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_5 :
    lm6LoAM1a_odBoxOk 4 ⟨103, 111, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_6 :
    lm6LoAM1a_odBoxOk 4 ⟨111, 119, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_7 :
    lm6LoAM1a_odBoxOk 4 ⟨119, 135, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_8 :
    lm6LoAM1a_odBoxOk 4 ⟨135, 151, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_9 :
    lm6LoAM1a_odBoxOk 4 ⟨151, 167, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_10 :
    lm6LoAM1a_odBoxOk 4 ⟨167, 183, 16, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_11 :
    lm6LoAM1a_odBoxOk 4 ⟨183, 215, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_12 :
    lm6LoAM1a_odBoxOk 4 ⟨215, 256, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 4
      16 1 5 1 lm6LoAM1a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od4_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od5_0 :
    lm6LoAM1a_odBoxOk 5 ⟨12, 13, 2, 10, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od5_1 :
    lm6LoAM1a_odBoxOk 5 ⟨13, 14, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od5_2 :
    lm6LoAM1a_odBoxOk 5 ⟨14, 15, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od5_3 :
    lm6LoAM1a_odBoxOk 5 ⟨15, 16, 2, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od5_4 :
    lm6LoAM1a_odBoxOk 5 ⟨8, 9, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od5_5 :
    lm6LoAM1a_odBoxOk 5 ⟨9, 10, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od5_6 :
    lm6LoAM1a_odBoxOk 5 ⟨10, 11, 1, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od5_7 :
    lm6LoAM1a_odBoxOk 5 ⟨11, 13, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od5_8 :
    lm6LoAM1a_odBoxOk 5 ⟨26, 29, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od5_9 :
    lm6LoAM1a_odBoxOk 5 ⟨29, 32, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 5
      16 1 6 1 lm6LoAM1a_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od5_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od6_0 :
    lm6LoAM1a_odBoxOk 6 ⟨14, 15, 2, 9, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od6_1 :
    lm6LoAM1a_odBoxOk 6 ⟨15, 16, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od6_2 :
    lm6LoAM1a_odBoxOk 6 ⟨16, 17, 2, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od6_3 :
    lm6LoAM1a_odBoxOk 6 ⟨17, 19, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od6_4 :
    lm6LoAM1a_odBoxOk 6 ⟨19, 21, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od6_5 :
    lm6LoAM1a_odBoxOk 6 ⟨21, 23, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od6_6 :
    lm6LoAM1a_odBoxOk 6 ⟨23, 27, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od6_7 :
    lm6LoAM1a_odBoxOk 6 ⟨27, 32, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 6
      16 1 7 1 lm6LoAM1a_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od6_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od7_0 :
    lm6LoAM1a_odBoxOk 7 ⟨16, 17, 2, 8, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od7_1 :
    lm6LoAM1a_odBoxOk 7 ⟨17, 18, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od7_2 :
    lm6LoAM1a_odBoxOk 7 ⟨9, 10, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od7_3 :
    lm6LoAM1a_odBoxOk 7 ⟨10, 11, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od7_4 :
    lm6LoAM1a_odBoxOk 7 ⟨11, 12, 1, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od7_5 :
    lm6LoAM1a_odBoxOk 7 ⟨12, 14, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od7_6 :
    lm6LoAM1a_odBoxOk 7 ⟨14, 16, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 7
      16 1 8 1 lm6LoAM1a_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od7_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od8_0 :
    lm6LoAM1a_odBoxOk 8 ⟨18, 19, 2, 7, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od8_1 :
    lm6LoAM1a_odBoxOk 8 ⟨19, 20, 2, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od8_2 :
    lm6LoAM1a_odBoxOk 8 ⟨10, 11, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od8_3 :
    lm6LoAM1a_odBoxOk 8 ⟨11, 12, 1, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od8_4 :
    lm6LoAM1a_odBoxOk 8 ⟨12, 13, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od8_5 :
    lm6LoAM1a_odBoxOk 8 ⟨13, 15, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od8_6 :
    lm6LoAM1a_odBoxOk 8 ⟨15, 16, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 8
      16 1 9 1 lm6LoAM1a_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od8_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od9_0 :
    lm6LoAM1a_odBoxOk 9 ⟨20, 21, 2, 6, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od9_1 :
    lm6LoAM1a_odBoxOk 9 ⟨21, 22, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od9_2 :
    lm6LoAM1a_odBoxOk 9 ⟨11, 12, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od9_3 :
    lm6LoAM1a_odBoxOk 9 ⟨12, 13, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od9_4 :
    lm6LoAM1a_odBoxOk 9 ⟨13, 15, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od9_5 :
    lm6LoAM1a_odBoxOk 9 ⟨15, 16, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 9
      16 1 10 1 lm6LoAM1a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od9_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od10_0 :
    lm6LoAM1a_odBoxOk 10 ⟨22, 23, 2, 5, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od10_1 :
    lm6LoAM1a_odBoxOk 10 ⟨23, 24, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od10_2 :
    lm6LoAM1a_odBoxOk 10 ⟨12, 13, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od10_3 :
    lm6LoAM1a_odBoxOk 10 ⟨13, 14, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od10_4 :
    lm6LoAM1a_odBoxOk 10 ⟨14, 16, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 10
      16 1 11 1 lm6LoAM1a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od10_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od11_0 :
    lm6LoAM1a_odBoxOk 11 ⟨24, 25, 2, 4, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od11_1 :
    lm6LoAM1a_odBoxOk 11 ⟨25, 26, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od11_2 :
    lm6LoAM1a_odBoxOk 11 ⟨13, 14, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od11_3 :
    lm6LoAM1a_odBoxOk 11 ⟨14, 16, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 11
      16 1 12 1 lm6LoAM1a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od11_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od12_0 :
    lm6LoAM1a_odBoxOk 12 ⟨26, 27, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od12_1 :
    lm6LoAM1a_odBoxOk 12 ⟨27, 28, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od12_2 :
    lm6LoAM1a_odBoxOk 12 ⟨14, 15, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od12_3 :
    lm6LoAM1a_odBoxOk 12 ⟨15, 16, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 12
      16 1 13 1 lm6LoAM1a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od12_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od13_0 :
    lm6LoAM1a_odBoxOk 13 ⟨28, 29, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od13_1 :
    lm6LoAM1a_odBoxOk 13 ⟨29, 30, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od13_2 :
    lm6LoAM1a_odBoxOk 13 ⟨15, 16, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 13
      16 1 14 1 lm6LoAM1a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od13_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_od14_0 :
    lm6LoAM1a_odBoxOk 14 ⟨30, 31, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od14_1 :
    lm6LoAM1a_odBoxOk 14 ⟨31, 32, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAM1a_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000 14
      16 1 15 1 lm6LoAM1a_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAM1a_od14_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAM1a_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm6LoAM1a_pPos lm6LoAM1a_pNeg
      lm6LoAM1a_pPosCol lm6LoAM1a_pNegCol 1029 1034 1100 1175 2000
      16 1 lm6LoAM1a_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm6LoAM1a_od0_ok
  | 1 => exact lm6LoAM1a_od1_ok
  | 2 => exact lm6LoAM1a_od2_ok
  | 3 => exact lm6LoAM1a_od3_ok
  | 4 => exact lm6LoAM1a_od4_ok
  | 5 => exact lm6LoAM1a_od5_ok
  | 6 => exact lm6LoAM1a_od6_ok
  | 7 => exact lm6LoAM1a_od7_ok
  | 8 => exact lm6LoAM1a_od8_ok
  | 9 => exact lm6LoAM1a_od9_ok
  | 10 => exact lm6LoAM1a_od10_ok
  | 11 => exact lm6LoAM1a_od11_ok
  | 12 => exact lm6LoAM1a_od12_ok
  | 13 => exact lm6LoAM1a_od13_ok
  | 14 => exact lm6LoAM1a_od14_ok
  | _ + 15 => simp [lm6LoAM1a_oddSpins] at hℓ

theorem lm6LoAM1a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1029 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1034 : ℝ) / 2000)
    (he0 : (1100 : ℝ) / 2000 ≤ de) (he1 : de ≤ (1175 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm6LoAM1a_excluded_of_parts
    lm6LoAM1a_iso_ok
    lm6LoAM1a_even_ok
    lm6LoAM1a_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
