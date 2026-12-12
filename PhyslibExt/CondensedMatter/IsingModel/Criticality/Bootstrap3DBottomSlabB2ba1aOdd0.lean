/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1aCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] x [1.0875, 1.1062]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..5]` for `botB2ba1a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1a_od0_0 :
    botB2ba1a_odBoxOk 0 ⟨24, 25, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_1 :
    botB2ba1a_odBoxOk 0 ⟨25, 27, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_2 :
    botB2ba1a_odBoxOk 0 ⟨27, 29, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_3 :
    botB2ba1a_odBoxOk 0 ⟨29, 31, 8, 37, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_4 :
    botB2ba1a_odBoxOk 0 ⟨31, 35, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_5 :
    botB2ba1a_odBoxOk 0 ⟨35, 39, 8, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_6 :
    botB2ba1a_odBoxOk 0 ⟨39, 43, 8, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_7 :
    botB2ba1a_odBoxOk 0 ⟨43, 47, 8, 35, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_8 :
    botB2ba1a_odBoxOk 0 ⟨47, 51, 8, 35, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_9 :
    botB2ba1a_odBoxOk 0 ⟨51, 59, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_10 :
    botB2ba1a_odBoxOk 0 ⟨59, 67, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_11 :
    botB2ba1a_odBoxOk 0 ⟨67, 75, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_12 :
    botB2ba1a_odBoxOk 0 ⟨75, 83, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_13 :
    botB2ba1a_odBoxOk 0 ⟨83, 91, 8, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_14 :
    botB2ba1a_odBoxOk 0 ⟨91, 107, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_15 :
    botB2ba1a_odBoxOk 0 ⟨107, 123, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_16 :
    botB2ba1a_odBoxOk 0 ⟨123, 139, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_17 :
    botB2ba1a_odBoxOk 0 ⟨139, 155, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_18 :
    botB2ba1a_odBoxOk 0 ⟨155, 171, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_19 :
    botB2ba1a_odBoxOk 0 ⟨171, 187, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_20 :
    botB2ba1a_odBoxOk 0 ⟨187, 219, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_21 :
    botB2ba1a_odBoxOk 0 ⟨219, 251, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_22 :
    botB2ba1a_odBoxOk 0 ⟨251, 283, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_23 :
    botB2ba1a_odBoxOk 0 ⟨283, 315, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od0_24 :
    botB2ba1a_odBoxOk 0 ⟨315, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 0
      40 1 3 1 botB2ba1a_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od0_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od1_0 :
    botB2ba1a_odBoxOk 1 ⟨32, 33, 16, 38, 10, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_1 :
    botB2ba1a_odBoxOk 1 ⟨33, 35, 16, 38, 9, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_2 :
    botB2ba1a_odBoxOk 1 ⟨35, 37, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_3 :
    botB2ba1a_odBoxOk 1 ⟨37, 39, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_4 :
    botB2ba1a_odBoxOk 1 ⟨39, 41, 16, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_5 :
    botB2ba1a_odBoxOk 1 ⟨41, 43, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_6 :
    botB2ba1a_odBoxOk 1 ⟨43, 45, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_7 :
    botB2ba1a_odBoxOk 1 ⟨45, 47, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_8 :
    botB2ba1a_odBoxOk 1 ⟨47, 49, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_9 :
    botB2ba1a_odBoxOk 1 ⟨49, 53, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_10 :
    botB2ba1a_odBoxOk 1 ⟨53, 57, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_11 :
    botB2ba1a_odBoxOk 1 ⟨57, 61, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_12 :
    botB2ba1a_odBoxOk 1 ⟨61, 65, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_13 :
    botB2ba1a_odBoxOk 1 ⟨65, 69, 16, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_14 :
    botB2ba1a_odBoxOk 1 ⟨69, 77, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_15 :
    botB2ba1a_odBoxOk 1 ⟨77, 85, 16, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_16 :
    botB2ba1a_odBoxOk 1 ⟨85, 93, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_17 :
    botB2ba1a_odBoxOk 1 ⟨93, 101, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_18 :
    botB2ba1a_odBoxOk 1 ⟨101, 117, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_19 :
    botB2ba1a_odBoxOk 1 ⟨117, 133, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_20 :
    botB2ba1a_odBoxOk 1 ⟨133, 149, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_21 :
    botB2ba1a_odBoxOk 1 ⟨149, 165, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_22 :
    botB2ba1a_odBoxOk 1 ⟨165, 181, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_23 :
    botB2ba1a_odBoxOk 1 ⟨181, 213, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_24 :
    botB2ba1a_odBoxOk 1 ⟨213, 245, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_25 :
    botB2ba1a_odBoxOk 1 ⟨245, 277, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_26 :
    botB2ba1a_odBoxOk 1 ⟨277, 309, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_27 :
    botB2ba1a_odBoxOk 1 ⟨309, 341, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_28 :
    botB2ba1a_odBoxOk 1 ⟨341, 405, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_29 :
    botB2ba1a_odBoxOk 1 ⟨405, 469, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_30 :
    botB2ba1a_odBoxOk 1 ⟨469, 533, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_31 :
    botB2ba1a_odBoxOk 1 ⟨533, 597, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od1_32 :
    botB2ba1a_odBoxOk 1 ⟨597, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 1
      40 1 2 1 botB2ba1a_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od1_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od2_0 :
    botB2ba1a_odBoxOk 2 ⟨24, 25, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_1 :
    botB2ba1a_odBoxOk 2 ⟨50, 51, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_2 :
    botB2ba1a_odBoxOk 2 ⟨51, 52, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_3 :
    botB2ba1a_odBoxOk 2 ⟨52, 53, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_4 :
    botB2ba1a_odBoxOk 2 ⟨53, 55, 16, 37, 11, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_5 :
    botB2ba1a_odBoxOk 2 ⟨55, 57, 16, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_6 :
    botB2ba1a_odBoxOk 2 ⟨57, 59, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_7 :
    botB2ba1a_odBoxOk 2 ⟨59, 63, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_8 :
    botB2ba1a_odBoxOk 2 ⟨63, 67, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_9 :
    botB2ba1a_odBoxOk 2 ⟨67, 71, 16, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_10 :
    botB2ba1a_odBoxOk 2 ⟨71, 79, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_11 :
    botB2ba1a_odBoxOk 2 ⟨79, 87, 16, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_12 :
    botB2ba1a_odBoxOk 2 ⟨87, 95, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_13 :
    botB2ba1a_odBoxOk 2 ⟨95, 103, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_14 :
    botB2ba1a_odBoxOk 2 ⟨103, 111, 16, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_15 :
    botB2ba1a_odBoxOk 2 ⟨111, 127, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_16 :
    botB2ba1a_odBoxOk 2 ⟨127, 143, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_17 :
    botB2ba1a_odBoxOk 2 ⟨143, 159, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_18 :
    botB2ba1a_odBoxOk 2 ⟨159, 175, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_19 :
    botB2ba1a_odBoxOk 2 ⟨175, 191, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_20 :
    botB2ba1a_odBoxOk 2 ⟨191, 223, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_21 :
    botB2ba1a_odBoxOk 2 ⟨223, 255, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_22 :
    botB2ba1a_odBoxOk 2 ⟨255, 287, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_23 :
    botB2ba1a_odBoxOk 2 ⟨287, 319, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_24 :
    botB2ba1a_odBoxOk 2 ⟨319, 351, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_25 :
    botB2ba1a_odBoxOk 2 ⟨351, 383, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_26 :
    botB2ba1a_odBoxOk 2 ⟨383, 447, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_27 :
    botB2ba1a_odBoxOk 2 ⟨447, 511, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_28 :
    botB2ba1a_odBoxOk 2 ⟨511, 575, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_29 :
    botB2ba1a_odBoxOk 2 ⟨575, 639, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od2_30 :
    botB2ba1a_odBoxOk 2 ⟨639, 640, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 2
      40 1 3 1 botB2ba1a_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od2_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od3_0 :
    botB2ba1a_odBoxOk 3 ⟨16, 17, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_1 :
    botB2ba1a_odBoxOk 3 ⟨17, 18, 4, 36, 10, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_2 :
    botB2ba1a_odBoxOk 3 ⟨36, 37, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_3 :
    botB2ba1a_odBoxOk 3 ⟨37, 38, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_4 :
    botB2ba1a_odBoxOk 3 ⟨38, 39, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_5 :
    botB2ba1a_odBoxOk 3 ⟨39, 40, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_6 :
    botB2ba1a_odBoxOk 3 ⟨20, 21, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_7 :
    botB2ba1a_odBoxOk 3 ⟨21, 22, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_8 :
    botB2ba1a_odBoxOk 3 ⟨22, 23, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_9 :
    botB2ba1a_odBoxOk 3 ⟨23, 25, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_10 :
    botB2ba1a_odBoxOk 3 ⟨25, 27, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_11 :
    botB2ba1a_odBoxOk 3 ⟨27, 29, 4, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_12 :
    botB2ba1a_odBoxOk 3 ⟨29, 33, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_13 :
    botB2ba1a_odBoxOk 3 ⟨33, 37, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_14 :
    botB2ba1a_odBoxOk 3 ⟨37, 41, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_15 :
    botB2ba1a_odBoxOk 3 ⟨41, 45, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_16 :
    botB2ba1a_odBoxOk 3 ⟨45, 49, 4, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_17 :
    botB2ba1a_odBoxOk 3 ⟨49, 57, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_18 :
    botB2ba1a_odBoxOk 3 ⟨57, 65, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_19 :
    botB2ba1a_odBoxOk 3 ⟨65, 73, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_20 :
    botB2ba1a_odBoxOk 3 ⟨73, 81, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_21 :
    botB2ba1a_odBoxOk 3 ⟨81, 89, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_22 :
    botB2ba1a_odBoxOk 3 ⟨89, 105, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_23 :
    botB2ba1a_odBoxOk 3 ⟨105, 121, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_24 :
    botB2ba1a_odBoxOk 3 ⟨121, 137, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_25 :
    botB2ba1a_odBoxOk 3 ⟨137, 153, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od3_26 :
    botB2ba1a_odBoxOk 3 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 3
      40 1 4 1 botB2ba1a_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od3_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od4_0 :
    botB2ba1a_odBoxOk 4 ⟨20, 21, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_1 :
    botB2ba1a_odBoxOk 4 ⟨21, 23, 4, 35, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_2 :
    botB2ba1a_odBoxOk 4 ⟨23, 24, 4, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_3 :
    botB2ba1a_odBoxOk 4 ⟨12, 13, 2, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_4 :
    botB2ba1a_odBoxOk 4 ⟨13, 14, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_5 :
    botB2ba1a_odBoxOk 4 ⟨14, 15, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_6 :
    botB2ba1a_odBoxOk 4 ⟨15, 16, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_7 :
    botB2ba1a_odBoxOk 4 ⟨8, 9, 1, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_8 :
    botB2ba1a_odBoxOk 4 ⟨9, 10, 1, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_9 :
    botB2ba1a_odBoxOk 4 ⟨10, 11, 1, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_10 :
    botB2ba1a_odBoxOk 4 ⟨11, 12, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_11 :
    botB2ba1a_odBoxOk 4 ⟨12, 13, 1, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_12 :
    botB2ba1a_odBoxOk 4 ⟨13, 15, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_13 :
    botB2ba1a_odBoxOk 4 ⟨15, 17, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_14 :
    botB2ba1a_odBoxOk 4 ⟨17, 19, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_15 :
    botB2ba1a_odBoxOk 4 ⟨19, 21, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_16 :
    botB2ba1a_odBoxOk 4 ⟨21, 23, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_17 :
    botB2ba1a_odBoxOk 4 ⟨23, 25, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_18 :
    botB2ba1a_odBoxOk 4 ⟨25, 29, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_19 :
    botB2ba1a_odBoxOk 4 ⟨29, 33, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_20 :
    botB2ba1a_odBoxOk 4 ⟨33, 37, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od4_21 :
    botB2ba1a_odBoxOk 4 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 4
      40 1 5 1 botB2ba1a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od4_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od5_0 :
    botB2ba1a_odBoxOk 5 ⟨24, 25, 4, 34, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_1 :
    botB2ba1a_odBoxOk 5 ⟨25, 26, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_2 :
    botB2ba1a_odBoxOk 5 ⟨52, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_3 :
    botB2ba1a_odBoxOk 5 ⟨53, 54, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_4 :
    botB2ba1a_odBoxOk 5 ⟨54, 55, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_5 :
    botB2ba1a_odBoxOk 5 ⟨55, 57, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_6 :
    botB2ba1a_odBoxOk 5 ⟨57, 59, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_7 :
    botB2ba1a_odBoxOk 5 ⟨59, 61, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_8 :
    botB2ba1a_odBoxOk 5 ⟨61, 65, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_9 :
    botB2ba1a_odBoxOk 5 ⟨65, 69, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_10 :
    botB2ba1a_odBoxOk 5 ⟨69, 73, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_11 :
    botB2ba1a_odBoxOk 5 ⟨73, 81, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_12 :
    botB2ba1a_odBoxOk 5 ⟨81, 89, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_13 :
    botB2ba1a_odBoxOk 5 ⟨89, 97, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_14 :
    botB2ba1a_odBoxOk 5 ⟨97, 105, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_15 :
    botB2ba1a_odBoxOk 5 ⟨105, 121, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_16 :
    botB2ba1a_odBoxOk 5 ⟨121, 137, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_17 :
    botB2ba1a_odBoxOk 5 ⟨137, 153, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_18 :
    botB2ba1a_odBoxOk 5 ⟨153, 169, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_19 :
    botB2ba1a_odBoxOk 5 ⟨169, 185, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_20 :
    botB2ba1a_odBoxOk 5 ⟨185, 217, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_21 :
    botB2ba1a_odBoxOk 5 ⟨217, 249, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_22 :
    botB2ba1a_odBoxOk 5 ⟨249, 281, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_23 :
    botB2ba1a_odBoxOk 5 ⟨281, 313, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od5_24 :
    botB2ba1a_odBoxOk 5 ⟨313, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 5
      40 1 6 1 botB2ba1a_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od5_24 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
