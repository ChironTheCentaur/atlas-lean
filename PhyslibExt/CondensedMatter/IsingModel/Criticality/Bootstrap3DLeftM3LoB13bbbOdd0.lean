/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13bbbCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5090, 0.5120] x [0.8938, 0.9000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..2]` for `lm3LoB13bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB13bbb_od0_0 :
    lm3LoB13bbb_odBoxOk 0 ⟨24, 25, 8, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_1 :
    lm3LoB13bbb_odBoxOk 0 ⟨25, 26, 8, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_2 :
    lm3LoB13bbb_odBoxOk 0 ⟨13, 14, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_3 :
    lm3LoB13bbb_odBoxOk 0 ⟨14, 15, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_4 :
    lm3LoB13bbb_odBoxOk 0 ⟨15, 16, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_5 :
    lm3LoB13bbb_odBoxOk 0 ⟨16, 17, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_6 :
    lm3LoB13bbb_odBoxOk 0 ⟨17, 18, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_7 :
    lm3LoB13bbb_odBoxOk 0 ⟨18, 19, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_8 :
    lm3LoB13bbb_odBoxOk 0 ⟨19, 20, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_9 :
    lm3LoB13bbb_odBoxOk 0 ⟨20, 21, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_10 :
    lm3LoB13bbb_odBoxOk 0 ⟨21, 22, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_11 :
    lm3LoB13bbb_odBoxOk 0 ⟨22, 23, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_12 :
    lm3LoB13bbb_odBoxOk 0 ⟨23, 25, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_13 :
    lm3LoB13bbb_odBoxOk 0 ⟨25, 27, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_14 :
    lm3LoB13bbb_odBoxOk 0 ⟨27, 29, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_15 :
    lm3LoB13bbb_odBoxOk 0 ⟨29, 31, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_16 :
    lm3LoB13bbb_odBoxOk 0 ⟨31, 35, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_17 :
    lm3LoB13bbb_odBoxOk 0 ⟨35, 39, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_18 :
    lm3LoB13bbb_odBoxOk 0 ⟨39, 43, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_19 :
    lm3LoB13bbb_odBoxOk 0 ⟨43, 47, 4, 14, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_20 :
    lm3LoB13bbb_odBoxOk 0 ⟨47, 55, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_21 :
    lm3LoB13bbb_odBoxOk 0 ⟨55, 63, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_22 :
    lm3LoB13bbb_odBoxOk 0 ⟨63, 71, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_23 :
    lm3LoB13bbb_odBoxOk 0 ⟨71, 79, 4, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_24 :
    lm3LoB13bbb_odBoxOk 0 ⟨79, 87, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od0_25 :
    lm3LoB13bbb_odBoxOk 0 ⟨87, 96, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3LoB13bbb_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bbb_pPos lm3LoB13bbb_pNeg
      lm3LoB13bbb_pPosCol lm3LoB13bbb_pNegCol 2036 2048 3575 3600 4000 0
      24 1 3 1 lm3LoB13bbb_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od0_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bbb_od1_0 :
    lm3LoB13bbb_odBoxOk 1 ⟨32, 33, 16, 22, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_1 :
    lm3LoB13bbb_odBoxOk 1 ⟨33, 34, 16, 22, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_2 :
    lm3LoB13bbb_odBoxOk 1 ⟨34, 35, 16, 22, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_3 :
    lm3LoB13bbb_odBoxOk 1 ⟨35, 36, 16, 22, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_4 :
    lm3LoB13bbb_odBoxOk 1 ⟨36, 37, 16, 22, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_5 :
    lm3LoB13bbb_odBoxOk 1 ⟨37, 39, 16, 22, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_6 :
    lm3LoB13bbb_odBoxOk 1 ⟨39, 41, 16, 22, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_7 :
    lm3LoB13bbb_odBoxOk 1 ⟨41, 42, 16, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_8 :
    lm3LoB13bbb_odBoxOk 1 ⟨42, 43, 16, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_9 :
    lm3LoB13bbb_odBoxOk 1 ⟨43, 44, 16, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_10 :
    lm3LoB13bbb_odBoxOk 1 ⟨44, 45, 16, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_11 :
    lm3LoB13bbb_odBoxOk 1 ⟨45, 47, 16, 22, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_12 :
    lm3LoB13bbb_odBoxOk 1 ⟨47, 49, 16, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_13 :
    lm3LoB13bbb_odBoxOk 1 ⟨49, 51, 16, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_14 :
    lm3LoB13bbb_odBoxOk 1 ⟨51, 53, 16, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_15 :
    lm3LoB13bbb_odBoxOk 1 ⟨53, 55, 16, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_16 :
    lm3LoB13bbb_odBoxOk 1 ⟨55, 57, 16, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_17 :
    lm3LoB13bbb_odBoxOk 1 ⟨57, 59, 16, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_18 :
    lm3LoB13bbb_odBoxOk 1 ⟨59, 61, 16, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_19 :
    lm3LoB13bbb_odBoxOk 1 ⟨61, 63, 16, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_20 :
    lm3LoB13bbb_odBoxOk 1 ⟨63, 65, 16, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_21 :
    lm3LoB13bbb_odBoxOk 1 ⟨65, 69, 16, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_22 :
    lm3LoB13bbb_odBoxOk 1 ⟨69, 73, 16, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_23 :
    lm3LoB13bbb_odBoxOk 1 ⟨73, 77, 16, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_24 :
    lm3LoB13bbb_odBoxOk 1 ⟨77, 81, 16, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_25 :
    lm3LoB13bbb_odBoxOk 1 ⟨81, 89, 16, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_26 :
    lm3LoB13bbb_odBoxOk 1 ⟨89, 97, 16, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_27 :
    lm3LoB13bbb_odBoxOk 1 ⟨97, 105, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_28 :
    lm3LoB13bbb_odBoxOk 1 ⟨105, 113, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_29 :
    lm3LoB13bbb_odBoxOk 1 ⟨113, 129, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_30 :
    lm3LoB13bbb_odBoxOk 1 ⟨129, 145, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_31 :
    lm3LoB13bbb_odBoxOk 1 ⟨145, 161, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_32 :
    lm3LoB13bbb_odBoxOk 1 ⟨161, 177, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_33 :
    lm3LoB13bbb_odBoxOk 1 ⟨177, 193, 16, 13, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_34 :
    lm3LoB13bbb_odBoxOk 1 ⟨193, 225, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_35 :
    lm3LoB13bbb_odBoxOk 1 ⟨225, 257, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_36 :
    lm3LoB13bbb_odBoxOk 1 ⟨257, 289, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_37 :
    lm3LoB13bbb_odBoxOk 1 ⟨289, 321, 16, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od1_38 :
    lm3LoB13bbb_odBoxOk 1 ⟨321, 384, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm3LoB13bbb_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bbb_pPos lm3LoB13bbb_pNeg
      lm3LoB13bbb_pPosCol lm3LoB13bbb_pNegCol 2036 2048 3575 3600 4000 1
      24 1 2 1 lm3LoB13bbb_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od1_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bbb_od2_0 :
    lm3LoB13bbb_odBoxOk 2 ⟨96, 97, 32, 21, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_1 :
    lm3LoB13bbb_odBoxOk 2 ⟨97, 98, 32, 21, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_2 :
    lm3LoB13bbb_odBoxOk 2 ⟨98, 99, 32, 21, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_3 :
    lm3LoB13bbb_odBoxOk 2 ⟨99, 101, 32, 21, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_4 :
    lm3LoB13bbb_odBoxOk 2 ⟨101, 105, 32, 21, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_5 :
    lm3LoB13bbb_odBoxOk 2 ⟨105, 109, 32, 21, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_6 :
    lm3LoB13bbb_odBoxOk 2 ⟨109, 113, 32, 21, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_7 :
    lm3LoB13bbb_odBoxOk 2 ⟨113, 117, 32, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_8 :
    lm3LoB13bbb_odBoxOk 2 ⟨117, 125, 32, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_9 :
    lm3LoB13bbb_odBoxOk 2 ⟨125, 133, 32, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_10 :
    lm3LoB13bbb_odBoxOk 2 ⟨133, 141, 32, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_11 :
    lm3LoB13bbb_odBoxOk 2 ⟨141, 149, 32, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_12 :
    lm3LoB13bbb_odBoxOk 2 ⟨149, 157, 32, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_13 :
    lm3LoB13bbb_odBoxOk 2 ⟨157, 165, 32, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_14 :
    lm3LoB13bbb_odBoxOk 2 ⟨165, 173, 32, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_15 :
    lm3LoB13bbb_odBoxOk 2 ⟨173, 181, 32, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_16 :
    lm3LoB13bbb_odBoxOk 2 ⟨181, 189, 32, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_17 :
    lm3LoB13bbb_odBoxOk 2 ⟨189, 205, 32, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_18 :
    lm3LoB13bbb_odBoxOk 2 ⟨205, 221, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_19 :
    lm3LoB13bbb_odBoxOk 2 ⟨221, 237, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_20 :
    lm3LoB13bbb_odBoxOk 2 ⟨237, 253, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_21 :
    lm3LoB13bbb_odBoxOk 2 ⟨253, 285, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_22 :
    lm3LoB13bbb_odBoxOk 2 ⟨285, 317, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_23 :
    lm3LoB13bbb_odBoxOk 2 ⟨317, 349, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_24 :
    lm3LoB13bbb_odBoxOk 2 ⟨349, 381, 32, 14, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_25 :
    lm3LoB13bbb_odBoxOk 2 ⟨381, 445, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_26 :
    lm3LoB13bbb_odBoxOk 2 ⟨445, 509, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_27 :
    lm3LoB13bbb_odBoxOk 2 ⟨509, 573, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_28 :
    lm3LoB13bbb_odBoxOk 2 ⟨573, 637, 32, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_29 :
    lm3LoB13bbb_odBoxOk 2 ⟨637, 701, 32, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_od2_30 :
    lm3LoB13bbb_odBoxOk 2 ⟨701, 768, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3LoB13bbb_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bbb_pPos lm3LoB13bbb_pNeg
      lm3LoB13bbb_pPosCol lm3LoB13bbb_pNegCol 2036 2048 3575 3600 4000 2
      24 1 3 1 lm3LoB13bbb_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_od2_30 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
