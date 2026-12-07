/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab3bCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] × [0.6875, 0.7000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `b1ab_3b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b1ab_3b_od0_0 :
    b1ab_3b_odBoxOk 0 ⟨48, 49, 16, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_1 :
    b1ab_3b_odBoxOk 0 ⟨49, 51, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_2 :
    b1ab_3b_odBoxOk 0 ⟨51, 53, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_3 :
    b1ab_3b_odBoxOk 0 ⟨53, 55, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_4 :
    b1ab_3b_odBoxOk 0 ⟨55, 57, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_5 :
    b1ab_3b_odBoxOk 0 ⟨57, 59, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_6 :
    b1ab_3b_odBoxOk 0 ⟨59, 61, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_7 :
    b1ab_3b_odBoxOk 0 ⟨61, 63, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_8 :
    b1ab_3b_odBoxOk 0 ⟨63, 65, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_9 :
    b1ab_3b_odBoxOk 0 ⟨65, 67, 16, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_10 :
    b1ab_3b_odBoxOk 0 ⟨67, 69, 16, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_11 :
    b1ab_3b_odBoxOk 0 ⟨69, 71, 16, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_12 :
    b1ab_3b_odBoxOk 0 ⟨71, 73, 16, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_13 :
    b1ab_3b_odBoxOk 0 ⟨73, 77, 16, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_14 :
    b1ab_3b_odBoxOk 0 ⟨77, 81, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_15 :
    b1ab_3b_odBoxOk 0 ⟨81, 85, 16, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_16 :
    b1ab_3b_odBoxOk 0 ⟨85, 93, 16, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_17 :
    b1ab_3b_odBoxOk 0 ⟨93, 101, 16, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_18 :
    b1ab_3b_odBoxOk 0 ⟨101, 109, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_19 :
    b1ab_3b_odBoxOk 0 ⟨109, 117, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_20 :
    b1ab_3b_odBoxOk 0 ⟨117, 133, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_21 :
    b1ab_3b_odBoxOk 0 ⟨133, 149, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_22 :
    b1ab_3b_odBoxOk 0 ⟨149, 165, 16, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od0_23 :
    b1ab_3b_odBoxOk 0 ⟨165, 192, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b1ab_3b_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3b_pPos b1ab_3b_pNeg
      b1ab_3b_pPosCol b1ab_3b_pNegCol 5170 5184 6875 7000 10000 0
      12 1 3 1 b1ab_3b_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od0_23 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
