/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab0Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] × [0.6000, 0.6250]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0, 1, 2]` for `b1ab_0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b1ab_0_od0_0 :
    b1ab_0_odBoxOk 0 ⟨24, 25, 8, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_1 :
    b1ab_0_odBoxOk 0 ⟨25, 26, 8, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_2 :
    b1ab_0_odBoxOk 0 ⟨26, 27, 8, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_3 :
    b1ab_0_odBoxOk 0 ⟨27, 29, 8, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_4 :
    b1ab_0_odBoxOk 0 ⟨29, 31, 8, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_5 :
    b1ab_0_odBoxOk 0 ⟨31, 33, 8, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_6 :
    b1ab_0_odBoxOk 0 ⟨33, 35, 8, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_7 :
    b1ab_0_odBoxOk 0 ⟨35, 37, 8, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_8 :
    b1ab_0_odBoxOk 0 ⟨37, 39, 8, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_9 :
    b1ab_0_odBoxOk 0 ⟨39, 41, 8, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_10 :
    b1ab_0_odBoxOk 0 ⟨41, 45, 8, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_11 :
    b1ab_0_odBoxOk 0 ⟨45, 49, 8, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_12 :
    b1ab_0_odBoxOk 0 ⟨49, 53, 8, 6, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_13 :
    b1ab_0_odBoxOk 0 ⟨53, 57, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_14 :
    b1ab_0_odBoxOk 0 ⟨57, 65, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_15 :
    b1ab_0_odBoxOk 0 ⟨65, 73, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_16 :
    b1ab_0_odBoxOk 0 ⟨73, 81, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od0_17 :
    b1ab_0_odBoxOk 0 ⟨81, 96, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b1ab_0_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_0_pPos b1ab_0_pNeg
      b1ab_0_pPosCol b1ab_0_pNegCol 2585 2592 3000 3125 5000 0
      12 1 3 1 b1ab_0_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od0_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_0_od1_0 :
    b1ab_0_odBoxOk 1 ⟨32, 33, 16, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_1 :
    b1ab_0_odBoxOk 1 ⟨33, 35, 16, 10, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_2 :
    b1ab_0_odBoxOk 1 ⟨35, 37, 16, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_3 :
    b1ab_0_odBoxOk 1 ⟨37, 39, 16, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_4 :
    b1ab_0_odBoxOk 1 ⟨39, 41, 16, 10, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_5 :
    b1ab_0_odBoxOk 1 ⟨41, 43, 16, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_6 :
    b1ab_0_odBoxOk 1 ⟨43, 45, 16, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_7 :
    b1ab_0_odBoxOk 1 ⟨45, 47, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_8 :
    b1ab_0_odBoxOk 1 ⟨47, 49, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_9 :
    b1ab_0_odBoxOk 1 ⟨49, 51, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_10 :
    b1ab_0_odBoxOk 1 ⟨51, 53, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_11 :
    b1ab_0_odBoxOk 1 ⟨53, 55, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_12 :
    b1ab_0_odBoxOk 1 ⟨55, 57, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_13 :
    b1ab_0_odBoxOk 1 ⟨57, 61, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_14 :
    b1ab_0_odBoxOk 1 ⟨61, 65, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_15 :
    b1ab_0_odBoxOk 1 ⟨65, 69, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_16 :
    b1ab_0_odBoxOk 1 ⟨69, 73, 16, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_17 :
    b1ab_0_odBoxOk 1 ⟨73, 81, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_18 :
    b1ab_0_odBoxOk 1 ⟨81, 89, 16, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_19 :
    b1ab_0_odBoxOk 1 ⟨89, 97, 16, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_20 :
    b1ab_0_odBoxOk 1 ⟨97, 105, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_21 :
    b1ab_0_odBoxOk 1 ⟨105, 121, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_22 :
    b1ab_0_odBoxOk 1 ⟨121, 137, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_23 :
    b1ab_0_odBoxOk 1 ⟨137, 153, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_24 :
    b1ab_0_odBoxOk 1 ⟨153, 185, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od1_25 :
    b1ab_0_odBoxOk 1 ⟨185, 192, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b1ab_0_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_0_pPos b1ab_0_pNeg
      b1ab_0_pPosCol b1ab_0_pNegCol 2585 2592 3000 3125 5000 1
      12 1 2 1 b1ab_0_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od1_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_0_od2_0 :
    b1ab_0_odBoxOk 2 ⟨192, 193, 64, 9, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_1 :
    b1ab_0_odBoxOk 2 ⟨386, 387, 128, 9, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_2 :
    b1ab_0_odBoxOk 2 ⟨387, 389, 128, 11, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_3 :
    b1ab_0_odBoxOk 2 ⟨389, 393, 128, 11, 11, 5, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_4 :
    b1ab_0_odBoxOk 2 ⟨393, 397, 128, 9, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_5 :
    b1ab_0_odBoxOk 2 ⟨397, 405, 128, 9, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_6 :
    b1ab_0_odBoxOk 2 ⟨405, 421, 128, 9, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_7 :
    b1ab_0_odBoxOk 2 ⟨421, 437, 128, 9, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_8 :
    b1ab_0_odBoxOk 2 ⟨437, 453, 128, 9, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_9 :
    b1ab_0_odBoxOk 2 ⟨453, 469, 128, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_10 :
    b1ab_0_odBoxOk 2 ⟨469, 485, 128, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_11 :
    b1ab_0_odBoxOk 2 ⟨485, 501, 128, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_12 :
    b1ab_0_odBoxOk 2 ⟨501, 533, 128, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_13 :
    b1ab_0_odBoxOk 2 ⟨533, 565, 128, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_14 :
    b1ab_0_odBoxOk 2 ⟨565, 597, 128, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_15 :
    b1ab_0_odBoxOk 2 ⟨597, 629, 128, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_16 :
    b1ab_0_odBoxOk 2 ⟨629, 661, 128, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_17 :
    b1ab_0_odBoxOk 2 ⟨661, 725, 128, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_18 :
    b1ab_0_odBoxOk 2 ⟨725, 789, 128, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_19 :
    b1ab_0_odBoxOk 2 ⟨789, 853, 128, 6, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_20 :
    b1ab_0_odBoxOk 2 ⟨853, 917, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_21 :
    b1ab_0_odBoxOk 2 ⟨917, 1045, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_22 :
    b1ab_0_odBoxOk 2 ⟨1045, 1173, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_23 :
    b1ab_0_odBoxOk 2 ⟨1173, 1301, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od2_24 :
    b1ab_0_odBoxOk 2 ⟨1301, 1536, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b1ab_0_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_0_pPos b1ab_0_pNeg
      b1ab_0_pPosCol b1ab_0_pNegCol 2585 2592 3000 3125 5000 2
      12 1 3 1 b1ab_0_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od2_24 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
