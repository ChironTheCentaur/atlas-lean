/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab3aCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] × [0.6750, 0.6875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..1]` for `b1ab_3a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b1ab_3a_od0_0 :
    b1ab_3a_odBoxOk 0 ⟨48, 49, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_1 :
    b1ab_3a_odBoxOk 0 ⟨49, 51, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_2 :
    b1ab_3a_odBoxOk 0 ⟨51, 53, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_3 :
    b1ab_3a_odBoxOk 0 ⟨53, 55, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_4 :
    b1ab_3a_odBoxOk 0 ⟨55, 57, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_5 :
    b1ab_3a_odBoxOk 0 ⟨57, 59, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_6 :
    b1ab_3a_odBoxOk 0 ⟨59, 61, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_7 :
    b1ab_3a_odBoxOk 0 ⟨61, 63, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_8 :
    b1ab_3a_odBoxOk 0 ⟨63, 65, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_9 :
    b1ab_3a_odBoxOk 0 ⟨65, 67, 16, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_10 :
    b1ab_3a_odBoxOk 0 ⟨67, 69, 16, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_11 :
    b1ab_3a_odBoxOk 0 ⟨69, 71, 16, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_12 :
    b1ab_3a_odBoxOk 0 ⟨71, 73, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_13 :
    b1ab_3a_odBoxOk 0 ⟨73, 77, 16, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_14 :
    b1ab_3a_odBoxOk 0 ⟨77, 81, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_15 :
    b1ab_3a_odBoxOk 0 ⟨81, 85, 16, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_16 :
    b1ab_3a_odBoxOk 0 ⟨85, 93, 16, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_17 :
    b1ab_3a_odBoxOk 0 ⟨93, 101, 16, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_18 :
    b1ab_3a_odBoxOk 0 ⟨101, 109, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_19 :
    b1ab_3a_odBoxOk 0 ⟨109, 125, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_20 :
    b1ab_3a_odBoxOk 0 ⟨125, 141, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_21 :
    b1ab_3a_odBoxOk 0 ⟨141, 157, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_22 :
    b1ab_3a_odBoxOk 0 ⟨157, 173, 16, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od0_23 :
    b1ab_3a_odBoxOk 0 ⟨173, 192, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b1ab_3a_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3a_pPos b1ab_3a_pNeg
      b1ab_3a_pPosCol b1ab_3a_pNegCol 5170 5184 6750 6875 10000 0
      12 1 3 1 b1ab_3a_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od0_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_3a_od1_0 :
    b1ab_3a_odBoxOk 1 ⟨32, 33, 16, 10, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_1 :
    b1ab_3a_odBoxOk 1 ⟨33, 34, 16, 10, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_2 :
    b1ab_3a_odBoxOk 1 ⟨17, 18, 8, 10, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_3 :
    b1ab_3a_odBoxOk 1 ⟨18, 19, 8, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_4 :
    b1ab_3a_odBoxOk 1 ⟨19, 20, 8, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_5 :
    b1ab_3a_odBoxOk 1 ⟨40, 41, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_6 :
    b1ab_3a_odBoxOk 1 ⟨41, 43, 16, 10, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_7 :
    b1ab_3a_odBoxOk 1 ⟨43, 45, 16, 10, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_8 :
    b1ab_3a_odBoxOk 1 ⟨45, 46, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_9 :
    b1ab_3a_odBoxOk 1 ⟨46, 47, 16, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_10 :
    b1ab_3a_odBoxOk 1 ⟨47, 48, 16, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_11 :
    b1ab_3a_odBoxOk 1 ⟨48, 49, 16, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_12 :
    b1ab_3a_odBoxOk 1 ⟨49, 50, 16, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_13 :
    b1ab_3a_odBoxOk 1 ⟨50, 51, 16, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_14 :
    b1ab_3a_odBoxOk 1 ⟨51, 52, 16, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_15 :
    b1ab_3a_odBoxOk 1 ⟨52, 53, 16, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_16 :
    b1ab_3a_odBoxOk 1 ⟨53, 54, 16, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_17 :
    b1ab_3a_odBoxOk 1 ⟨54, 55, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_18 :
    b1ab_3a_odBoxOk 1 ⟨55, 57, 16, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_19 :
    b1ab_3a_odBoxOk 1 ⟨57, 59, 16, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_20 :
    b1ab_3a_odBoxOk 1 ⟨59, 61, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_21 :
    b1ab_3a_odBoxOk 1 ⟨61, 63, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_22 :
    b1ab_3a_odBoxOk 1 ⟨63, 67, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_23 :
    b1ab_3a_odBoxOk 1 ⟨67, 71, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_24 :
    b1ab_3a_odBoxOk 1 ⟨71, 75, 16, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_25 :
    b1ab_3a_odBoxOk 1 ⟨75, 79, 16, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_26 :
    b1ab_3a_odBoxOk 1 ⟨79, 87, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_27 :
    b1ab_3a_odBoxOk 1 ⟨87, 95, 16, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_28 :
    b1ab_3a_odBoxOk 1 ⟨95, 103, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_29 :
    b1ab_3a_odBoxOk 1 ⟨103, 119, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_30 :
    b1ab_3a_odBoxOk 1 ⟨119, 135, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_31 :
    b1ab_3a_odBoxOk 1 ⟨135, 151, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_32 :
    b1ab_3a_odBoxOk 1 ⟨151, 167, 16, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3a_od1_33 :
    b1ab_3a_odBoxOk 1 ⟨167, 192, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b1ab_3a_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3a_pPos b1ab_3a_pNeg
      b1ab_3a_pPosCol b1ab_3a_pNegCol 5170 5184 6750 6875 10000 1
      12 1 2 1 b1ab_3a_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3a_od1_33 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
