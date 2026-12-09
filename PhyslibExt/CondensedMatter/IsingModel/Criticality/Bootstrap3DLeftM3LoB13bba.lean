/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13bbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13bbaOdd0

/-!
# Mixed Odd Continuum (Final) for `[0.5090, 0.5120] x [0.8875, 0.8938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..22]` for `lm3LoB13bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB13bba_od3_0 :
    lm3LoB13bba_odBoxOk 3 ⟨32, 33, 8, 20, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_1 :
    lm3LoB13bba_odBoxOk 3 ⟨66, 67, 16, 20, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_2 :
    lm3LoB13bba_odBoxOk 3 ⟨67, 68, 16, 20, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_3 :
    lm3LoB13bba_odBoxOk 3 ⟨68, 69, 16, 20, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_4 :
    lm3LoB13bba_odBoxOk 3 ⟨69, 71, 16, 20, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_5 :
    lm3LoB13bba_odBoxOk 3 ⟨71, 73, 16, 20, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_6 :
    lm3LoB13bba_odBoxOk 3 ⟨73, 75, 16, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_7 :
    lm3LoB13bba_odBoxOk 3 ⟨75, 77, 16, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_8 :
    lm3LoB13bba_odBoxOk 3 ⟨77, 81, 16, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_9 :
    lm3LoB13bba_odBoxOk 3 ⟨81, 85, 16, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_10 :
    lm3LoB13bba_odBoxOk 3 ⟨85, 89, 16, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_11 :
    lm3LoB13bba_odBoxOk 3 ⟨89, 97, 16, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_12 :
    lm3LoB13bba_odBoxOk 3 ⟨97, 105, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_13 :
    lm3LoB13bba_odBoxOk 3 ⟨105, 113, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_14 :
    lm3LoB13bba_odBoxOk 3 ⟨113, 121, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_15 :
    lm3LoB13bba_odBoxOk 3 ⟨121, 137, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_16 :
    lm3LoB13bba_odBoxOk 3 ⟨137, 153, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_17 :
    lm3LoB13bba_odBoxOk 3 ⟨153, 169, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_18 :
    lm3LoB13bba_odBoxOk 3 ⟨169, 185, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_19 :
    lm3LoB13bba_odBoxOk 3 ⟨185, 217, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_20 :
    lm3LoB13bba_odBoxOk 3 ⟨217, 249, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_21 :
    lm3LoB13bba_odBoxOk 3 ⟨249, 281, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_22 :
    lm3LoB13bba_odBoxOk 3 ⟨281, 313, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_23 :
    lm3LoB13bba_odBoxOk 3 ⟨313, 345, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_24 :
    lm3LoB13bba_odBoxOk 3 ⟨345, 384, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 3
      24 1 4 1 lm3LoB13bba_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od3_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od4_0 :
    lm3LoB13bba_odBoxOk 4 ⟨40, 41, 8, 19, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_1 :
    lm3LoB13bba_odBoxOk 4 ⟨41, 42, 8, 19, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_2 :
    lm3LoB13bba_odBoxOk 4 ⟨42, 43, 8, 19, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_3 :
    lm3LoB13bba_odBoxOk 4 ⟨43, 45, 8, 19, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_4 :
    lm3LoB13bba_odBoxOk 4 ⟨45, 47, 8, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_5 :
    lm3LoB13bba_odBoxOk 4 ⟨47, 49, 8, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_6 :
    lm3LoB13bba_odBoxOk 4 ⟨49, 53, 8, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_7 :
    lm3LoB13bba_odBoxOk 4 ⟨53, 57, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_8 :
    lm3LoB13bba_odBoxOk 4 ⟨57, 61, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_9 :
    lm3LoB13bba_odBoxOk 4 ⟨61, 65, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_10 :
    lm3LoB13bba_odBoxOk 4 ⟨65, 73, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_11 :
    lm3LoB13bba_odBoxOk 4 ⟨73, 81, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_12 :
    lm3LoB13bba_odBoxOk 4 ⟨81, 89, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_13 :
    lm3LoB13bba_odBoxOk 4 ⟨89, 97, 8, 13, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_14 :
    lm3LoB13bba_odBoxOk 4 ⟨97, 113, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_15 :
    lm3LoB13bba_odBoxOk 4 ⟨113, 129, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_16 :
    lm3LoB13bba_odBoxOk 4 ⟨129, 145, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_17 :
    lm3LoB13bba_odBoxOk 4 ⟨145, 161, 8, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_18 :
    lm3LoB13bba_odBoxOk 4 ⟨161, 192, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 4
      24 1 5 1 lm3LoB13bba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od4_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od5_0 :
    lm3LoB13bba_odBoxOk 5 ⟨24, 25, 4, 18, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_1 :
    lm3LoB13bba_odBoxOk 5 ⟨25, 26, 4, 18, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_2 :
    lm3LoB13bba_odBoxOk 5 ⟨26, 27, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_3 :
    lm3LoB13bba_odBoxOk 5 ⟨27, 28, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_4 :
    lm3LoB13bba_odBoxOk 5 ⟨14, 15, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_5 :
    lm3LoB13bba_odBoxOk 5 ⟨15, 16, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_6 :
    lm3LoB13bba_odBoxOk 5 ⟨16, 17, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_7 :
    lm3LoB13bba_odBoxOk 5 ⟨17, 19, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_8 :
    lm3LoB13bba_odBoxOk 5 ⟨19, 21, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_9 :
    lm3LoB13bba_odBoxOk 5 ⟨21, 23, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_10 :
    lm3LoB13bba_odBoxOk 5 ⟨23, 25, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_11 :
    lm3LoB13bba_odBoxOk 5 ⟨25, 29, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_12 :
    lm3LoB13bba_odBoxOk 5 ⟨29, 33, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_13 :
    lm3LoB13bba_odBoxOk 5 ⟨33, 37, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_14 :
    lm3LoB13bba_odBoxOk 5 ⟨37, 41, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_15 :
    lm3LoB13bba_odBoxOk 5 ⟨41, 48, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 5
      24 1 6 1 lm3LoB13bba_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od5_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od6_0 :
    lm3LoB13bba_odBoxOk 6 ⟨28, 29, 4, 17, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_1 :
    lm3LoB13bba_odBoxOk 6 ⟨29, 30, 4, 17, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_2 :
    lm3LoB13bba_odBoxOk 6 ⟨30, 31, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_3 :
    lm3LoB13bba_odBoxOk 6 ⟨31, 33, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_4 :
    lm3LoB13bba_odBoxOk 6 ⟨33, 35, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_5 :
    lm3LoB13bba_odBoxOk 6 ⟨35, 39, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_6 :
    lm3LoB13bba_odBoxOk 6 ⟨39, 43, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_7 :
    lm3LoB13bba_odBoxOk 6 ⟨43, 47, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_8 :
    lm3LoB13bba_odBoxOk 6 ⟨47, 51, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_9 :
    lm3LoB13bba_odBoxOk 6 ⟨51, 59, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_10 :
    lm3LoB13bba_odBoxOk 6 ⟨59, 67, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_11 :
    lm3LoB13bba_odBoxOk 6 ⟨67, 75, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_12 :
    lm3LoB13bba_odBoxOk 6 ⟨75, 83, 4, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_13 :
    lm3LoB13bba_odBoxOk 6 ⟨83, 96, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 6
      24 1 7 1 lm3LoB13bba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od6_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od7_0 :
    lm3LoB13bba_odBoxOk 7 ⟨16, 17, 2, 16, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_1 :
    lm3LoB13bba_odBoxOk 7 ⟨34, 35, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_2 :
    lm3LoB13bba_odBoxOk 7 ⟨35, 37, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_3 :
    lm3LoB13bba_odBoxOk 7 ⟨37, 39, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_4 :
    lm3LoB13bba_odBoxOk 7 ⟨39, 43, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_5 :
    lm3LoB13bba_odBoxOk 7 ⟨43, 47, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_6 :
    lm3LoB13bba_odBoxOk 7 ⟨47, 51, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_7 :
    lm3LoB13bba_odBoxOk 7 ⟨51, 55, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_8 :
    lm3LoB13bba_odBoxOk 7 ⟨55, 63, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_9 :
    lm3LoB13bba_odBoxOk 7 ⟨63, 71, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_10 :
    lm3LoB13bba_odBoxOk 7 ⟨71, 79, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_11 :
    lm3LoB13bba_odBoxOk 7 ⟨79, 87, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_12 :
    lm3LoB13bba_odBoxOk 7 ⟨87, 96, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 7
      24 1 8 1 lm3LoB13bba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od7_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od8_0 :
    lm3LoB13bba_odBoxOk 8 ⟨18, 19, 2, 15, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od8_1 :
    lm3LoB13bba_odBoxOk 8 ⟨19, 20, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od8_2 :
    lm3LoB13bba_odBoxOk 8 ⟨20, 21, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od8_3 :
    lm3LoB13bba_odBoxOk 8 ⟨21, 23, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od8_4 :
    lm3LoB13bba_odBoxOk 8 ⟨23, 25, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od8_5 :
    lm3LoB13bba_odBoxOk 8 ⟨25, 27, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od8_6 :
    lm3LoB13bba_odBoxOk 8 ⟨27, 31, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od8_7 :
    lm3LoB13bba_odBoxOk 8 ⟨31, 35, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od8_8 :
    lm3LoB13bba_odBoxOk 8 ⟨35, 39, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od8_9 :
    lm3LoB13bba_odBoxOk 8 ⟨39, 43, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od8_10 :
    lm3LoB13bba_odBoxOk 8 ⟨43, 48, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 8
      24 1 9 1 lm3LoB13bba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od8_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od9_0 :
    lm3LoB13bba_odBoxOk 9 ⟨20, 21, 2, 14, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od9_1 :
    lm3LoB13bba_odBoxOk 9 ⟨21, 22, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od9_2 :
    lm3LoB13bba_odBoxOk 9 ⟨22, 23, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od9_3 :
    lm3LoB13bba_odBoxOk 9 ⟨23, 25, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od9_4 :
    lm3LoB13bba_odBoxOk 9 ⟨25, 27, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od9_5 :
    lm3LoB13bba_odBoxOk 9 ⟨27, 29, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od9_6 :
    lm3LoB13bba_odBoxOk 9 ⟨29, 33, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od9_7 :
    lm3LoB13bba_odBoxOk 9 ⟨33, 37, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od9_8 :
    lm3LoB13bba_odBoxOk 9 ⟨37, 41, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od9_9 :
    lm3LoB13bba_odBoxOk 9 ⟨41, 48, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 9
      24 1 10 1 lm3LoB13bba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od9_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od10_0 :
    lm3LoB13bba_odBoxOk 10 ⟨22, 23, 2, 13, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od10_1 :
    lm3LoB13bba_odBoxOk 10 ⟨23, 24, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od10_2 :
    lm3LoB13bba_odBoxOk 10 ⟨12, 13, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od10_3 :
    lm3LoB13bba_odBoxOk 10 ⟨13, 14, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od10_4 :
    lm3LoB13bba_odBoxOk 10 ⟨14, 15, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od10_5 :
    lm3LoB13bba_odBoxOk 10 ⟨15, 17, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od10_6 :
    lm3LoB13bba_odBoxOk 10 ⟨17, 19, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od10_7 :
    lm3LoB13bba_odBoxOk 10 ⟨19, 21, 1, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od10_8 :
    lm3LoB13bba_odBoxOk 10 ⟨21, 24, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 10
      24 1 11 1 lm3LoB13bba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od10_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od11_0 :
    lm3LoB13bba_odBoxOk 11 ⟨24, 25, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od11_1 :
    lm3LoB13bba_odBoxOk 11 ⟨25, 26, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od11_2 :
    lm3LoB13bba_odBoxOk 11 ⟨13, 14, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od11_3 :
    lm3LoB13bba_odBoxOk 11 ⟨14, 15, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od11_4 :
    lm3LoB13bba_odBoxOk 11 ⟨15, 16, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od11_5 :
    lm3LoB13bba_odBoxOk 11 ⟨16, 18, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od11_6 :
    lm3LoB13bba_odBoxOk 11 ⟨18, 20, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od11_7 :
    lm3LoB13bba_odBoxOk 11 ⟨20, 22, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od11_8 :
    lm3LoB13bba_odBoxOk 11 ⟨22, 24, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 11
      24 1 12 1 lm3LoB13bba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od11_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od12_0 :
    lm3LoB13bba_odBoxOk 12 ⟨26, 27, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od12_1 :
    lm3LoB13bba_odBoxOk 12 ⟨27, 28, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od12_2 :
    lm3LoB13bba_odBoxOk 12 ⟨14, 15, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od12_3 :
    lm3LoB13bba_odBoxOk 12 ⟨15, 16, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od12_4 :
    lm3LoB13bba_odBoxOk 12 ⟨16, 18, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od12_5 :
    lm3LoB13bba_odBoxOk 12 ⟨18, 20, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od12_6 :
    lm3LoB13bba_odBoxOk 12 ⟨20, 22, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od12_7 :
    lm3LoB13bba_odBoxOk 12 ⟨22, 24, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 12
      24 1 13 1 lm3LoB13bba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od12_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od13_0 :
    lm3LoB13bba_odBoxOk 13 ⟨28, 29, 2, 10, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od13_1 :
    lm3LoB13bba_odBoxOk 13 ⟨29, 30, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od13_2 :
    lm3LoB13bba_odBoxOk 13 ⟨15, 16, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od13_3 :
    lm3LoB13bba_odBoxOk 13 ⟨16, 17, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od13_4 :
    lm3LoB13bba_odBoxOk 13 ⟨17, 19, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od13_5 :
    lm3LoB13bba_odBoxOk 13 ⟨19, 21, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od13_6 :
    lm3LoB13bba_odBoxOk 13 ⟨21, 24, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 13
      24 1 14 1 lm3LoB13bba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od13_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od14_0 :
    lm3LoB13bba_odBoxOk 14 ⟨30, 31, 2, 9, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od14_1 :
    lm3LoB13bba_odBoxOk 14 ⟨31, 32, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od14_2 :
    lm3LoB13bba_odBoxOk 14 ⟨16, 17, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od14_3 :
    lm3LoB13bba_odBoxOk 14 ⟨17, 18, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od14_4 :
    lm3LoB13bba_odBoxOk 14 ⟨18, 20, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od14_5 :
    lm3LoB13bba_odBoxOk 14 ⟨20, 22, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od14_6 :
    lm3LoB13bba_odBoxOk 14 ⟨22, 24, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 14
      24 1 15 1 lm3LoB13bba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od14_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od15_0 :
    lm3LoB13bba_odBoxOk 15 ⟨32, 33, 2, 8, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od15_1 :
    lm3LoB13bba_odBoxOk 15 ⟨33, 34, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od15_2 :
    lm3LoB13bba_odBoxOk 15 ⟨17, 18, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od15_3 :
    lm3LoB13bba_odBoxOk 15 ⟨18, 19, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od15_4 :
    lm3LoB13bba_odBoxOk 15 ⟨19, 21, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od15_5 :
    lm3LoB13bba_odBoxOk 15 ⟨21, 24, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 15
      24 1 16 1 lm3LoB13bba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od15_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od16_0 :
    lm3LoB13bba_odBoxOk 16 ⟨34, 35, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od16_1 :
    lm3LoB13bba_odBoxOk 16 ⟨35, 36, 2, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od16_2 :
    lm3LoB13bba_odBoxOk 16 ⟨18, 19, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od16_3 :
    lm3LoB13bba_odBoxOk 16 ⟨19, 20, 1, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od16_4 :
    lm3LoB13bba_odBoxOk 16 ⟨20, 22, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od16_5 :
    lm3LoB13bba_odBoxOk 16 ⟨22, 24, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 16
      24 1 17 1 lm3LoB13bba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od16_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od17_0 :
    lm3LoB13bba_odBoxOk 17 ⟨36, 37, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od17_1 :
    lm3LoB13bba_odBoxOk 17 ⟨37, 38, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od17_2 :
    lm3LoB13bba_odBoxOk 17 ⟨19, 20, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od17_3 :
    lm3LoB13bba_odBoxOk 17 ⟨20, 21, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od17_4 :
    lm3LoB13bba_odBoxOk 17 ⟨21, 23, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od17_5 :
    lm3LoB13bba_odBoxOk 17 ⟨23, 24, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 17
      24 1 18 1 lm3LoB13bba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od17_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od18_0 :
    lm3LoB13bba_odBoxOk 18 ⟨38, 39, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od18_1 :
    lm3LoB13bba_odBoxOk 18 ⟨39, 40, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od18_2 :
    lm3LoB13bba_odBoxOk 18 ⟨20, 21, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od18_3 :
    lm3LoB13bba_odBoxOk 18 ⟨21, 23, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od18_4 :
    lm3LoB13bba_odBoxOk 18 ⟨23, 24, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 18
      24 1 19 1 lm3LoB13bba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od18_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od19_0 :
    lm3LoB13bba_odBoxOk 19 ⟨40, 41, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od19_1 :
    lm3LoB13bba_odBoxOk 19 ⟨41, 42, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od19_2 :
    lm3LoB13bba_odBoxOk 19 ⟨21, 22, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od19_3 :
    lm3LoB13bba_odBoxOk 19 ⟨22, 24, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 19
      24 1 20 1 lm3LoB13bba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od19_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od20_0 :
    lm3LoB13bba_odBoxOk 20 ⟨42, 43, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od20_1 :
    lm3LoB13bba_odBoxOk 20 ⟨43, 44, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od20_2 :
    lm3LoB13bba_odBoxOk 20 ⟨22, 23, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od20_3 :
    lm3LoB13bba_odBoxOk 20 ⟨23, 24, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 20
      24 1 21 1 lm3LoB13bba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od20_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od21_0 :
    lm3LoB13bba_odBoxOk 21 ⟨44, 45, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od21_1 :
    lm3LoB13bba_odBoxOk 21 ⟨45, 46, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od21_2 :
    lm3LoB13bba_odBoxOk 21 ⟨23, 24, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 21
      24 1 22 1 lm3LoB13bba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od21_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_od22_0 :
    lm3LoB13bba_odBoxOk 22 ⟨46, 47, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od22_1 :
    lm3LoB13bba_odBoxOk 22 ⟨47, 48, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bba_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000 22
      24 1 23 1 lm3LoB13bba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bba_od22_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm3LoB13bba_pPos lm3LoB13bba_pNeg
      lm3LoB13bba_pPosCol lm3LoB13bba_pNegCol 2036 2048 3550 3575 4000
      24 1 lm3LoB13bba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm3LoB13bba_od0_ok
  | 1 => exact lm3LoB13bba_od1_ok
  | 2 => exact lm3LoB13bba_od2_ok
  | 3 => exact lm3LoB13bba_od3_ok
  | 4 => exact lm3LoB13bba_od4_ok
  | 5 => exact lm3LoB13bba_od5_ok
  | 6 => exact lm3LoB13bba_od6_ok
  | 7 => exact lm3LoB13bba_od7_ok
  | 8 => exact lm3LoB13bba_od8_ok
  | 9 => exact lm3LoB13bba_od9_ok
  | 10 => exact lm3LoB13bba_od10_ok
  | 11 => exact lm3LoB13bba_od11_ok
  | 12 => exact lm3LoB13bba_od12_ok
  | 13 => exact lm3LoB13bba_od13_ok
  | 14 => exact lm3LoB13bba_od14_ok
  | 15 => exact lm3LoB13bba_od15_ok
  | 16 => exact lm3LoB13bba_od16_ok
  | 17 => exact lm3LoB13bba_od17_ok
  | 18 => exact lm3LoB13bba_od18_ok
  | 19 => exact lm3LoB13bba_od19_ok
  | 20 => exact lm3LoB13bba_od20_ok
  | 21 => exact lm3LoB13bba_od21_ok
  | 22 => exact lm3LoB13bba_od22_ok
  | _ + 23 => simp [lm3LoB13bba_oddSpins] at hℓ

theorem lm3LoB13bba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2036 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2048 : ℝ) / 4000)
    (he0 : (3550 : ℝ) / 4000 ≤ de) (he1 : de ≤ (3575 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm3LoB13bba_excluded_of_cont
    lm3LoB13bba_even_ok
    lm3LoB13bba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
