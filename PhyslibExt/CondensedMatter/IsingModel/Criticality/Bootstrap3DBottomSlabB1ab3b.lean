/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab3bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab3bOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab3bOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] × [0.6875, 0.7000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..10]` for `b1ab_3b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b1ab_3b_od2_0 :
    b1ab_3b_odBoxOk 2 ⟨96, 97, 32, 9, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_1 :
    b1ab_3b_odBoxOk 2 ⟨97, 98, 32, 9, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_2 :
    b1ab_3b_odBoxOk 2 ⟨49, 50, 16, 9, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_3 :
    b1ab_3b_odBoxOk 2 ⟨50, 51, 16, 9, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_4 :
    b1ab_3b_odBoxOk 2 ⟨51, 53, 16, 9, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_5 :
    b1ab_3b_odBoxOk 2 ⟨53, 55, 16, 9, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_6 :
    b1ab_3b_odBoxOk 2 ⟨55, 57, 16, 9, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_7 :
    b1ab_3b_odBoxOk 2 ⟨57, 59, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_8 :
    b1ab_3b_odBoxOk 2 ⟨59, 61, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_9 :
    b1ab_3b_odBoxOk 2 ⟨61, 63, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_10 :
    b1ab_3b_odBoxOk 2 ⟨63, 65, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_11 :
    b1ab_3b_odBoxOk 2 ⟨65, 67, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_12 :
    b1ab_3b_odBoxOk 2 ⟨67, 69, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_13 :
    b1ab_3b_odBoxOk 2 ⟨69, 71, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_14 :
    b1ab_3b_odBoxOk 2 ⟨71, 73, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_15 :
    b1ab_3b_odBoxOk 2 ⟨73, 77, 16, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_16 :
    b1ab_3b_odBoxOk 2 ⟨77, 81, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_17 :
    b1ab_3b_odBoxOk 2 ⟨81, 85, 16, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_18 :
    b1ab_3b_odBoxOk 2 ⟨85, 89, 16, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_19 :
    b1ab_3b_odBoxOk 2 ⟨89, 97, 16, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_20 :
    b1ab_3b_odBoxOk 2 ⟨97, 105, 16, 6, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_21 :
    b1ab_3b_odBoxOk 2 ⟨105, 113, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_22 :
    b1ab_3b_odBoxOk 2 ⟨113, 129, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_23 :
    b1ab_3b_odBoxOk 2 ⟨129, 145, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_24 :
    b1ab_3b_odBoxOk 2 ⟨145, 161, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_25 :
    b1ab_3b_odBoxOk 2 ⟨161, 192, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3b_pPos b1ab_3b_pNeg
      b1ab_3b_pPosCol b1ab_3b_pNegCol 5170 5184 6875 7000 10000 2
      12 1 3 1 b1ab_3b_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od2_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_3b_od3_0 :
    b1ab_3b_odBoxOk 3 ⟨64, 65, 16, 8, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_1 :
    b1ab_3b_odBoxOk 3 ⟨260, 261, 64, 8, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_2 :
    b1ab_3b_odBoxOk 3 ⟨522, 523, 128, 8, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_3 :
    b1ab_3b_odBoxOk 3 ⟨523, 525, 128, 10, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_4 :
    b1ab_3b_odBoxOk 3 ⟨525, 529, 128, 10, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_5 :
    b1ab_3b_odBoxOk 3 ⟨529, 537, 128, 10, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_6 :
    b1ab_3b_odBoxOk 3 ⟨537, 545, 128, 10, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_7 :
    b1ab_3b_odBoxOk 3 ⟨545, 553, 128, 8, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_8 :
    b1ab_3b_odBoxOk 3 ⟨553, 569, 128, 8, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_9 :
    b1ab_3b_odBoxOk 3 ⟨569, 585, 128, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_10 :
    b1ab_3b_odBoxOk 3 ⟨585, 617, 128, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_11 :
    b1ab_3b_odBoxOk 3 ⟨617, 649, 128, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_12 :
    b1ab_3b_odBoxOk 3 ⟨649, 681, 128, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_13 :
    b1ab_3b_odBoxOk 3 ⟨681, 745, 128, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_14 :
    b1ab_3b_odBoxOk 3 ⟨745, 809, 128, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_15 :
    b1ab_3b_odBoxOk 3 ⟨809, 873, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_16 :
    b1ab_3b_odBoxOk 3 ⟨873, 937, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_17 :
    b1ab_3b_odBoxOk 3 ⟨937, 1065, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_18 :
    b1ab_3b_odBoxOk 3 ⟨1065, 1193, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_19 :
    b1ab_3b_odBoxOk 3 ⟨1193, 1321, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_20 :
    b1ab_3b_odBoxOk 3 ⟨1321, 1536, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3b_pPos b1ab_3b_pNeg
      b1ab_3b_pPosCol b1ab_3b_pNegCol 5170 5184 6875 7000 10000 3
      12 1 4 1 b1ab_3b_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od3_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_3b_od4_0 :
    b1ab_3b_odBoxOk 4 ⟨80, 81, 16, 7, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_1 :
    b1ab_3b_odBoxOk 4 ⟨81, 82, 16, 7, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_2 :
    b1ab_3b_odBoxOk 4 ⟨82, 83, 16, 7, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_3 :
    b1ab_3b_odBoxOk 4 ⟨83, 85, 16, 7, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_4 :
    b1ab_3b_odBoxOk 4 ⟨85, 89, 16, 7, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_5 :
    b1ab_3b_odBoxOk 4 ⟨89, 93, 16, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_6 :
    b1ab_3b_odBoxOk 4 ⟨93, 97, 16, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_7 :
    b1ab_3b_odBoxOk 4 ⟨97, 105, 16, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_8 :
    b1ab_3b_odBoxOk 4 ⟨105, 113, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_9 :
    b1ab_3b_odBoxOk 4 ⟨113, 121, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_10 :
    b1ab_3b_odBoxOk 4 ⟨121, 137, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_11 :
    b1ab_3b_odBoxOk 4 ⟨137, 153, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_12 :
    b1ab_3b_odBoxOk 4 ⟨153, 169, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_13 :
    b1ab_3b_odBoxOk 4 ⟨169, 192, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3b_pPos b1ab_3b_pNeg
      b1ab_3b_pPosCol b1ab_3b_pNegCol 5170 5184 6875 7000 10000 4
      12 1 5 1 b1ab_3b_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od4_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_3b_od5_0 :
    b1ab_3b_odBoxOk 5 ⟨24, 25, 4, 6, 4, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od5_1 :
    b1ab_3b_odBoxOk 5 ⟨25, 27, 4, 6, 5, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od5_2 :
    b1ab_3b_odBoxOk 5 ⟨27, 29, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od5_3 :
    b1ab_3b_odBoxOk 5 ⟨29, 31, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od5_4 :
    b1ab_3b_odBoxOk 5 ⟨31, 35, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od5_5 :
    b1ab_3b_odBoxOk 5 ⟨35, 39, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od5_6 :
    b1ab_3b_odBoxOk 5 ⟨39, 43, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od5_7 :
    b1ab_3b_odBoxOk 5 ⟨43, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3b_pPos b1ab_3b_pNeg
      b1ab_3b_pPosCol b1ab_3b_pNegCol 5170 5184 6875 7000 10000 5
      12 1 6 1 b1ab_3b_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od5_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_3b_od6_0 :
    b1ab_3b_odBoxOk 6 ⟨14, 15, 2, 5, 5, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od6_1 :
    b1ab_3b_odBoxOk 6 ⟨15, 16, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od6_2 :
    b1ab_3b_odBoxOk 6 ⟨16, 17, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od6_3 :
    b1ab_3b_odBoxOk 6 ⟨17, 19, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od6_4 :
    b1ab_3b_odBoxOk 6 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od6_5 :
    b1ab_3b_odBoxOk 6 ⟨21, 24, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3b_pPos b1ab_3b_pNeg
      b1ab_3b_pPosCol b1ab_3b_pNegCol 5170 5184 6875 7000 10000 6
      12 1 7 1 b1ab_3b_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od6_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_3b_od7_0 :
    b1ab_3b_odBoxOk 7 ⟨16, 17, 2, 4, 4, 3, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od7_1 :
    b1ab_3b_odBoxOk 7 ⟨17, 18, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od7_2 :
    b1ab_3b_odBoxOk 7 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od7_3 :
    b1ab_3b_odBoxOk 7 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od7_4 :
    b1ab_3b_odBoxOk 7 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3b_pPos b1ab_3b_pNeg
      b1ab_3b_pPosCol b1ab_3b_pNegCol 5170 5184 6875 7000 10000 7
      12 1 8 1 b1ab_3b_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od7_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_3b_od8_0 :
    b1ab_3b_odBoxOk 8 ⟨18, 19, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od8_1 :
    b1ab_3b_odBoxOk 8 ⟨19, 20, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od8_2 :
    b1ab_3b_odBoxOk 8 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od8_3 :
    b1ab_3b_odBoxOk 8 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3b_pPos b1ab_3b_pNeg
      b1ab_3b_pPosCol b1ab_3b_pNegCol 5170 5184 6875 7000 10000 8
      12 1 9 1 b1ab_3b_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od8_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_3b_od9_0 :
    b1ab_3b_odBoxOk 9 ⟨20, 21, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od9_1 :
    b1ab_3b_odBoxOk 9 ⟨21, 22, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od9_2 :
    b1ab_3b_odBoxOk 9 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3b_pPos b1ab_3b_pNeg
      b1ab_3b_pPosCol b1ab_3b_pNegCol 5170 5184 6875 7000 10000 9
      12 1 10 1 b1ab_3b_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od9_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_3b_od10_0 :
    b1ab_3b_odBoxOk 10 ⟨22, 23, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od10_1 :
    b1ab_3b_odBoxOk 10 ⟨23, 24, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3b_pPos b1ab_3b_pNeg
      b1ab_3b_pPosCol b1ab_3b_pNegCol 5170 5184 6875 7000 10000 10
      12 1 11 1 b1ab_3b_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od10_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_3b_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I b1ab_3b_pPos b1ab_3b_pNeg
      b1ab_3b_pPosCol b1ab_3b_pNegCol 5170 5184 6875 7000 10000
      12 1 b1ab_3b_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b1ab_3b_od0_ok
  | 1 => exact b1ab_3b_od1_ok
  | 2 => exact b1ab_3b_od2_ok
  | 3 => exact b1ab_3b_od3_ok
  | 4 => exact b1ab_3b_od4_ok
  | 5 => exact b1ab_3b_od5_ok
  | 6 => exact b1ab_3b_od6_ok
  | 7 => exact b1ab_3b_od7_ok
  | 8 => exact b1ab_3b_od8_ok
  | 9 => exact b1ab_3b_od9_ok
  | 10 => exact b1ab_3b_od10_ok
  | _ + 11 => simp [b1ab_3b_oddSpins] at hℓ

theorem b1ab_3b_excluded.{u, v} {ds de : ℝ}
    (hs0 : (5170 : ℝ) / 10000 ≤ ds) (hs1 : ds ≤ (5184 : ℝ) / 10000)
    (he0 : (6875 : ℝ) / 10000 ≤ de) (he1 : de ≤ (7000 : ℝ) / 10000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  b1ab_3b_excluded_of_odd b1ab_3b_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
