/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13bbbCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5145, 0.5170] x [0.8938, 0.9000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..1]` for `lm6LoB13bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB13bbb_od0_0 :
    lm6LoB13bbb_odBoxOk 0 ⟨48, 49, 16, 17, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_1 :
    lm6LoB13bbb_odBoxOk 0 ⟨49, 51, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_2 :
    lm6LoB13bbb_odBoxOk 0 ⟨51, 53, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_3 :
    lm6LoB13bbb_odBoxOk 0 ⟨53, 57, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_4 :
    lm6LoB13bbb_odBoxOk 0 ⟨57, 61, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_5 :
    lm6LoB13bbb_odBoxOk 0 ⟨61, 65, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_6 :
    lm6LoB13bbb_odBoxOk 0 ⟨65, 69, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_7 :
    lm6LoB13bbb_odBoxOk 0 ⟨69, 73, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_8 :
    lm6LoB13bbb_odBoxOk 0 ⟨73, 77, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_9 :
    lm6LoB13bbb_odBoxOk 0 ⟨77, 81, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_10 :
    lm6LoB13bbb_odBoxOk 0 ⟨81, 85, 16, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_11 :
    lm6LoB13bbb_odBoxOk 0 ⟨85, 89, 16, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_12 :
    lm6LoB13bbb_odBoxOk 0 ⟨89, 93, 16, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_13 :
    lm6LoB13bbb_odBoxOk 0 ⟨93, 101, 16, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_14 :
    lm6LoB13bbb_odBoxOk 0 ⟨101, 109, 16, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_15 :
    lm6LoB13bbb_odBoxOk 0 ⟨109, 117, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_16 :
    lm6LoB13bbb_odBoxOk 0 ⟨117, 125, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_17 :
    lm6LoB13bbb_odBoxOk 0 ⟨125, 141, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_18 :
    lm6LoB13bbb_odBoxOk 0 ⟨141, 157, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_19 :
    lm6LoB13bbb_odBoxOk 0 ⟨157, 173, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_20 :
    lm6LoB13bbb_odBoxOk 0 ⟨173, 189, 16, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_21 :
    lm6LoB13bbb_odBoxOk 0 ⟨189, 221, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_22 :
    lm6LoB13bbb_odBoxOk 0 ⟨221, 253, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_23 :
    lm6LoB13bbb_odBoxOk 0 ⟨253, 285, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od0_24 :
    lm6LoB13bbb_odBoxOk 0 ⟨285, 320, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoB13bbb_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13bbb_pPos lm6LoB13bbb_pNeg
      lm6LoB13bbb_pPosCol lm6LoB13bbb_pNegCol 2058 2068 3575 3600 4000 0
      20 1 3 1 lm6LoB13bbb_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od0_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB13bbb_od1_0 :
    lm6LoB13bbb_odBoxOk 1 ⟨64, 65, 32, 18, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_1 :
    lm6LoB13bbb_odBoxOk 1 ⟨65, 67, 32, 18, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_2 :
    lm6LoB13bbb_odBoxOk 1 ⟨67, 69, 32, 18, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_3 :
    lm6LoB13bbb_odBoxOk 1 ⟨69, 71, 32, 18, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_4 :
    lm6LoB13bbb_odBoxOk 1 ⟨71, 75, 32, 18, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_5 :
    lm6LoB13bbb_odBoxOk 1 ⟨75, 79, 32, 18, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_6 :
    lm6LoB13bbb_odBoxOk 1 ⟨79, 83, 32, 18, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_7 :
    lm6LoB13bbb_odBoxOk 1 ⟨83, 85, 32, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_8 :
    lm6LoB13bbb_odBoxOk 1 ⟨85, 87, 32, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_9 :
    lm6LoB13bbb_odBoxOk 1 ⟨87, 89, 32, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_10 :
    lm6LoB13bbb_odBoxOk 1 ⟨89, 91, 32, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_11 :
    lm6LoB13bbb_odBoxOk 1 ⟨91, 93, 32, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_12 :
    lm6LoB13bbb_odBoxOk 1 ⟨93, 95, 32, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_13 :
    lm6LoB13bbb_odBoxOk 1 ⟨95, 97, 32, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_14 :
    lm6LoB13bbb_odBoxOk 1 ⟨97, 99, 32, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_15 :
    lm6LoB13bbb_odBoxOk 1 ⟨99, 101, 32, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_16 :
    lm6LoB13bbb_odBoxOk 1 ⟨101, 103, 32, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_17 :
    lm6LoB13bbb_odBoxOk 1 ⟨103, 105, 32, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_18 :
    lm6LoB13bbb_odBoxOk 1 ⟨105, 107, 32, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_19 :
    lm6LoB13bbb_odBoxOk 1 ⟨107, 111, 32, 17, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_20 :
    lm6LoB13bbb_odBoxOk 1 ⟨111, 115, 32, 17, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_21 :
    lm6LoB13bbb_odBoxOk 1 ⟨115, 119, 32, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_22 :
    lm6LoB13bbb_odBoxOk 1 ⟨119, 123, 32, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_23 :
    lm6LoB13bbb_odBoxOk 1 ⟨123, 127, 32, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_24 :
    lm6LoB13bbb_odBoxOk 1 ⟨127, 131, 32, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_25 :
    lm6LoB13bbb_odBoxOk 1 ⟨131, 139, 32, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_26 :
    lm6LoB13bbb_odBoxOk 1 ⟨139, 147, 32, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_27 :
    lm6LoB13bbb_odBoxOk 1 ⟨147, 155, 32, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_28 :
    lm6LoB13bbb_odBoxOk 1 ⟨155, 163, 32, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_29 :
    lm6LoB13bbb_odBoxOk 1 ⟨163, 179, 32, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_30 :
    lm6LoB13bbb_odBoxOk 1 ⟨179, 195, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_31 :
    lm6LoB13bbb_odBoxOk 1 ⟨195, 211, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_32 :
    lm6LoB13bbb_odBoxOk 1 ⟨211, 227, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_33 :
    lm6LoB13bbb_odBoxOk 1 ⟨227, 259, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_34 :
    lm6LoB13bbb_odBoxOk 1 ⟨259, 291, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_35 :
    lm6LoB13bbb_odBoxOk 1 ⟨291, 323, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_36 :
    lm6LoB13bbb_odBoxOk 1 ⟨323, 355, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_37 :
    lm6LoB13bbb_odBoxOk 1 ⟨355, 387, 32, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_38 :
    lm6LoB13bbb_odBoxOk 1 ⟨387, 451, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_39 :
    lm6LoB13bbb_odBoxOk 1 ⟨451, 515, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_40 :
    lm6LoB13bbb_odBoxOk 1 ⟨1030, 1155, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_od1_41 :
    lm6LoB13bbb_odBoxOk 1 ⟨1155, 1280, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoB13bbb_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13bbb_pPos lm6LoB13bbb_pNeg
      lm6LoB13bbb_pPosCol lm6LoB13bbb_pNegCol 2058 2068 3575 3600 4000 1
      20 1 2 1 lm6LoB13bbb_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_od1_41 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
