/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab3bCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5170, 0.5184] × [0.6875, 0.7000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b1ab_3b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b1ab_3b_od1_0 :
    b1ab_3b_odBoxOk 1 ⟨32, 33, 16, 10, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_1 :
    b1ab_3b_odBoxOk 1 ⟨33, 34, 16, 10, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_2 :
    b1ab_3b_odBoxOk 1 ⟨17, 18, 8, 10, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_3 :
    b1ab_3b_odBoxOk 1 ⟨18, 19, 8, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_4 :
    b1ab_3b_odBoxOk 1 ⟨19, 20, 8, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_5 :
    b1ab_3b_odBoxOk 1 ⟨40, 41, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_6 :
    b1ab_3b_odBoxOk 1 ⟨41, 42, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_7 :
    b1ab_3b_odBoxOk 1 ⟨42, 43, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_8 :
    b1ab_3b_odBoxOk 1 ⟨43, 44, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_9 :
    b1ab_3b_odBoxOk 1 ⟨44, 45, 16, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_10 :
    b1ab_3b_odBoxOk 1 ⟨45, 46, 16, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_11 :
    b1ab_3b_odBoxOk 1 ⟨46, 47, 16, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_12 :
    b1ab_3b_odBoxOk 1 ⟨47, 48, 16, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_13 :
    b1ab_3b_odBoxOk 1 ⟨48, 49, 16, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_14 :
    b1ab_3b_odBoxOk 1 ⟨49, 50, 16, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_15 :
    b1ab_3b_odBoxOk 1 ⟨100, 101, 32, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_16 :
    b1ab_3b_odBoxOk 1 ⟨101, 102, 32, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_17 :
    b1ab_3b_odBoxOk 1 ⟨204, 205, 64, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_18 :
    b1ab_3b_odBoxOk 1 ⟨205, 206, 64, 9, 9, 2, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_19 :
    b1ab_3b_odBoxOk 1 ⟨103, 104, 32, 11, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_20 :
    b1ab_3b_odBoxOk 1 ⟨52, 53, 16, 11, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_21 :
    b1ab_3b_odBoxOk 1 ⟨53, 54, 16, 11, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_22 :
    b1ab_3b_odBoxOk 1 ⟨54, 55, 16, 11, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_23 :
    b1ab_3b_odBoxOk 1 ⟨110, 111, 32, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_24 :
    b1ab_3b_odBoxOk 1 ⟨111, 113, 32, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_25 :
    b1ab_3b_odBoxOk 1 ⟨113, 115, 32, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_26 :
    b1ab_3b_odBoxOk 1 ⟨115, 119, 32, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_27 :
    b1ab_3b_odBoxOk 1 ⟨119, 123, 32, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_28 :
    b1ab_3b_odBoxOk 1 ⟨123, 127, 32, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_29 :
    b1ab_3b_odBoxOk 1 ⟨127, 135, 32, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_30 :
    b1ab_3b_odBoxOk 1 ⟨135, 143, 32, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_31 :
    b1ab_3b_odBoxOk 1 ⟨143, 151, 32, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_32 :
    b1ab_3b_odBoxOk 1 ⟨151, 159, 32, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_33 :
    b1ab_3b_odBoxOk 1 ⟨159, 175, 32, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_34 :
    b1ab_3b_odBoxOk 1 ⟨175, 191, 32, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_35 :
    b1ab_3b_odBoxOk 1 ⟨191, 207, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_36 :
    b1ab_3b_odBoxOk 1 ⟨207, 239, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_37 :
    b1ab_3b_odBoxOk 1 ⟨239, 271, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_38 :
    b1ab_3b_odBoxOk 1 ⟨271, 303, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_39 :
    b1ab_3b_odBoxOk 1 ⟨303, 335, 32, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_3b_od1_40 :
    b1ab_3b_odBoxOk 1 ⟨335, 384, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b1ab_3b_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_3b_pPos b1ab_3b_pNeg
      b1ab_3b_pPosCol b1ab_3b_pNegCol 5170 5184 6875 7000 10000 1
      12 1 2 1 b1ab_3b_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_3b_od1_40 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
