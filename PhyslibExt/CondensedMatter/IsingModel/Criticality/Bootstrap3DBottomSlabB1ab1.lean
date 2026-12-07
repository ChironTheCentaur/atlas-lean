/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab1Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab1Odd0

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] × [0.6250, 0.6500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10]` for `b1ab_1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b1ab_1_od2_0 :
    b1ab_1_odBoxOk 2 ⟨96, 97, 32, 9, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_1 :
    b1ab_1_odBoxOk 2 ⟨194, 195, 64, 9, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_2 :
    b1ab_1_odBoxOk 2 ⟨195, 197, 64, 9, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_3 :
    b1ab_1_odBoxOk 2 ⟨197, 201, 64, 9, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_4 :
    b1ab_1_odBoxOk 2 ⟨201, 205, 64, 9, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_5 :
    b1ab_1_odBoxOk 2 ⟨205, 213, 64, 9, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_6 :
    b1ab_1_odBoxOk 2 ⟨213, 221, 64, 9, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_7 :
    b1ab_1_odBoxOk 2 ⟨221, 229, 64, 9, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_8 :
    b1ab_1_odBoxOk 2 ⟨229, 237, 64, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_9 :
    b1ab_1_odBoxOk 2 ⟨237, 245, 64, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_10 :
    b1ab_1_odBoxOk 2 ⟨245, 253, 64, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_11 :
    b1ab_1_odBoxOk 2 ⟨253, 261, 64, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_12 :
    b1ab_1_odBoxOk 2 ⟨261, 277, 64, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_13 :
    b1ab_1_odBoxOk 2 ⟨277, 293, 64, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_14 :
    b1ab_1_odBoxOk 2 ⟨293, 309, 64, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_15 :
    b1ab_1_odBoxOk 2 ⟨309, 325, 64, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_16 :
    b1ab_1_odBoxOk 2 ⟨325, 341, 64, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_17 :
    b1ab_1_odBoxOk 2 ⟨341, 373, 64, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_18 :
    b1ab_1_odBoxOk 2 ⟨373, 405, 64, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_19 :
    b1ab_1_odBoxOk 2 ⟨405, 437, 64, 6, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_20 :
    b1ab_1_odBoxOk 2 ⟨437, 469, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_21 :
    b1ab_1_odBoxOk 2 ⟨469, 533, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_22 :
    b1ab_1_odBoxOk 2 ⟨533, 597, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_23 :
    b1ab_1_odBoxOk 2 ⟨597, 661, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_24 :
    b1ab_1_odBoxOk 2 ⟨661, 768, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_1_pPos b1ab_1_pNeg
      b1ab_1_pPosCol b1ab_1_pNegCol 2585 2592 3125 3250 5000 2
      12 1 3 1 b1ab_1_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od2_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_1_od3_0 :
    b1ab_1_odBoxOk 3 ⟨32, 33, 8, 8, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_1 :
    b1ab_1_odBoxOk 3 ⟨33, 34, 8, 8, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_2 :
    b1ab_1_odBoxOk 3 ⟨34, 35, 8, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_3 :
    b1ab_1_odBoxOk 3 ⟨35, 37, 8, 8, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_4 :
    b1ab_1_odBoxOk 3 ⟨37, 39, 8, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_5 :
    b1ab_1_odBoxOk 3 ⟨39, 41, 8, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_6 :
    b1ab_1_odBoxOk 3 ⟨41, 43, 8, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_7 :
    b1ab_1_odBoxOk 3 ⟨43, 47, 8, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_8 :
    b1ab_1_odBoxOk 3 ⟨47, 51, 8, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_9 :
    b1ab_1_odBoxOk 3 ⟨51, 55, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_10 :
    b1ab_1_odBoxOk 3 ⟨55, 63, 8, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_11 :
    b1ab_1_odBoxOk 3 ⟨63, 71, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_12 :
    b1ab_1_odBoxOk 3 ⟨71, 79, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_13 :
    b1ab_1_odBoxOk 3 ⟨79, 87, 8, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_14 :
    b1ab_1_odBoxOk 3 ⟨87, 96, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_1_pPos b1ab_1_pNeg
      b1ab_1_pPosCol b1ab_1_pNegCol 2585 2592 3125 3250 5000 3
      12 1 4 1 b1ab_1_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od3_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_1_od4_0 :
    b1ab_1_odBoxOk 4 ⟨80, 81, 16, 7, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_1 :
    b1ab_1_odBoxOk 4 ⟨81, 82, 16, 7, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_2 :
    b1ab_1_odBoxOk 4 ⟨41, 42, 8, 7, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_3 :
    b1ab_1_odBoxOk 4 ⟨21, 22, 4, 7, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_4 :
    b1ab_1_odBoxOk 4 ⟨22, 23, 4, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_5 :
    b1ab_1_odBoxOk 4 ⟨23, 24, 4, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_6 :
    b1ab_1_odBoxOk 4 ⟨12, 13, 2, 6, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_7 :
    b1ab_1_odBoxOk 4 ⟨13, 14, 2, 6, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_8 :
    b1ab_1_odBoxOk 4 ⟨14, 15, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_9 :
    b1ab_1_odBoxOk 4 ⟨15, 17, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_10 :
    b1ab_1_odBoxOk 4 ⟨17, 19, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_11 :
    b1ab_1_odBoxOk 4 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_12 :
    b1ab_1_odBoxOk 4 ⟨21, 24, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_1_pPos b1ab_1_pNeg
      b1ab_1_pPosCol b1ab_1_pNegCol 2585 2592 3125 3250 5000 4
      12 1 5 1 b1ab_1_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od4_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_1_od5_0 :
    b1ab_1_odBoxOk 5 ⟨24, 25, 4, 6, 4, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od5_1 :
    b1ab_1_odBoxOk 5 ⟨25, 27, 4, 6, 5, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od5_2 :
    b1ab_1_odBoxOk 5 ⟨27, 29, 4, 6, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od5_3 :
    b1ab_1_odBoxOk 5 ⟨29, 31, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od5_4 :
    b1ab_1_odBoxOk 5 ⟨31, 35, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od5_5 :
    b1ab_1_odBoxOk 5 ⟨35, 39, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od5_6 :
    b1ab_1_odBoxOk 5 ⟨39, 43, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od5_7 :
    b1ab_1_odBoxOk 5 ⟨43, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_1_pPos b1ab_1_pNeg
      b1ab_1_pPosCol b1ab_1_pNegCol 2585 2592 3125 3250 5000 5
      12 1 6 1 b1ab_1_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od5_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_1_od6_0 :
    b1ab_1_odBoxOk 6 ⟨14, 15, 2, 5, 5, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od6_1 :
    b1ab_1_odBoxOk 6 ⟨15, 16, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od6_2 :
    b1ab_1_odBoxOk 6 ⟨16, 17, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od6_3 :
    b1ab_1_odBoxOk 6 ⟨17, 19, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od6_4 :
    b1ab_1_odBoxOk 6 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od6_5 :
    b1ab_1_odBoxOk 6 ⟨21, 24, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_1_pPos b1ab_1_pNeg
      b1ab_1_pPosCol b1ab_1_pNegCol 2585 2592 3125 3250 5000 6
      12 1 7 1 b1ab_1_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od6_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_1_od7_0 :
    b1ab_1_odBoxOk 7 ⟨16, 17, 2, 4, 4, 3, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od7_1 :
    b1ab_1_odBoxOk 7 ⟨17, 18, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od7_2 :
    b1ab_1_odBoxOk 7 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od7_3 :
    b1ab_1_odBoxOk 7 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od7_4 :
    b1ab_1_odBoxOk 7 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_1_pPos b1ab_1_pNeg
      b1ab_1_pPosCol b1ab_1_pNegCol 2585 2592 3125 3250 5000 7
      12 1 8 1 b1ab_1_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od7_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_1_od8_0 :
    b1ab_1_odBoxOk 8 ⟨18, 19, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od8_1 :
    b1ab_1_odBoxOk 8 ⟨19, 20, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od8_2 :
    b1ab_1_odBoxOk 8 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od8_3 :
    b1ab_1_odBoxOk 8 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_1_pPos b1ab_1_pNeg
      b1ab_1_pPosCol b1ab_1_pNegCol 2585 2592 3125 3250 5000 8
      12 1 9 1 b1ab_1_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od8_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_1_od9_0 :
    b1ab_1_odBoxOk 9 ⟨20, 21, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od9_1 :
    b1ab_1_odBoxOk 9 ⟨21, 22, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od9_2 :
    b1ab_1_odBoxOk 9 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_1_pPos b1ab_1_pNeg
      b1ab_1_pPosCol b1ab_1_pNegCol 2585 2592 3125 3250 5000 9
      12 1 10 1 b1ab_1_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od9_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_1_od10_0 :
    b1ab_1_odBoxOk 10 ⟨22, 23, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem b1ab_1_od10_1 :
    b1ab_1_odBoxOk 10 ⟨23, 24, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_1_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_1_pPos b1ab_1_pNeg
      b1ab_1_pPosCol b1ab_1_pNegCol 2585 2592 3125 3250 5000 10
      12 1 11 1 b1ab_1_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_1_od10_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_1_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I b1ab_1_pPos b1ab_1_pNeg
      b1ab_1_pPosCol b1ab_1_pNegCol 2585 2592 3125 3250 5000
      12 1 b1ab_1_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b1ab_1_od0_ok
  | 1 => exact b1ab_1_od1_ok
  | 2 => exact b1ab_1_od2_ok
  | 3 => exact b1ab_1_od3_ok
  | 4 => exact b1ab_1_od4_ok
  | 5 => exact b1ab_1_od5_ok
  | 6 => exact b1ab_1_od6_ok
  | 7 => exact b1ab_1_od7_ok
  | 8 => exact b1ab_1_od8_ok
  | 9 => exact b1ab_1_od9_ok
  | 10 => exact b1ab_1_od10_ok
  | _ + 11 => simp [b1ab_1_oddSpins] at hℓ

theorem b1ab_1_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2585 : ℝ) / 5000 ≤ ds) (hs1 : ds ≤ (2592 : ℝ) / 5000)
    (he0 : (3125 : ℝ) / 5000 ≤ de) (he1 : de ≤ (3250 : ℝ) / 5000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  b1ab_1_excluded_of_odd b1ab_1_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
