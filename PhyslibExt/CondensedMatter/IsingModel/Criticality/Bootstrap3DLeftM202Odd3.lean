/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM202Core

/-!
# Mixed Odd Continuum Chunk 3 for `[0.5030, 0.5045] x [1.1150, 1.1275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `lm202` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm202_od3_0 :
    lm202_odBoxOk 3 ⟨64, 65, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od3_1 :
    lm202_odBoxOk 3 ⟨65, 66, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od3_2 :
    lm202_odBoxOk 3 ⟨66, 67, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od3_3 :
    lm202_odBoxOk 3 ⟨67, 68, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od3_4 :
    lm202_odBoxOk 3 ⟨68, 69, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od3_5 :
    lm202_odBoxOk 3 ⟨69, 70, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od3_6 :
    lm202_odBoxOk 3 ⟨70, 71, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od3_7 :
    lm202_odBoxOk 3 ⟨71, 72, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od3_8 :
    lm202_odBoxOk 3 ⟨72, 73, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_9 :
    lm202_odBoxOk 3 ⟨73, 74, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_10 :
    lm202_odBoxOk 3 ⟨74, 75, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_11 :
    lm202_odBoxOk 3 ⟨75, 76, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_12 :
    lm202_odBoxOk 3 ⟨76, 77, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_13 :
    lm202_odBoxOk 3 ⟨77, 79, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_14 :
    lm202_odBoxOk 3 ⟨79, 81, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_15 :
    lm202_odBoxOk 3 ⟨81, 83, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_16 :
    lm202_odBoxOk 3 ⟨83, 85, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_17 :
    lm202_odBoxOk 3 ⟨85, 87, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_18 :
    lm202_odBoxOk 3 ⟨87, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_19 :
    lm202_odBoxOk 3 ⟨89, 93, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_20 :
    lm202_odBoxOk 3 ⟨93, 97, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_21 :
    lm202_odBoxOk 3 ⟨97, 101, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_22 :
    lm202_odBoxOk 3 ⟨101, 105, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_23 :
    lm202_odBoxOk 3 ⟨105, 109, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_24 :
    lm202_odBoxOk 3 ⟨109, 113, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_25 :
    lm202_odBoxOk 3 ⟨113, 117, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_26 :
    lm202_odBoxOk 3 ⟨117, 121, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_27 :
    lm202_odBoxOk 3 ⟨121, 125, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_28 :
    lm202_odBoxOk 3 ⟨125, 129, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_29 :
    lm202_odBoxOk 3 ⟨129, 133, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_30 :
    lm202_odBoxOk 3 ⟨133, 137, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_31 :
    lm202_odBoxOk 3 ⟨137, 141, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_32 :
    lm202_odBoxOk 3 ⟨141, 145, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_33 :
    lm202_odBoxOk 3 ⟨145, 149, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_34 :
    lm202_odBoxOk 3 ⟨149, 153, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_35 :
    lm202_odBoxOk 3 ⟨153, 161, 16, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_36 :
    lm202_odBoxOk 3 ⟨161, 169, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_37 :
    lm202_odBoxOk 3 ⟨169, 177, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_38 :
    lm202_odBoxOk 3 ⟨177, 185, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_39 :
    lm202_odBoxOk 3 ⟨185, 193, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_40 :
    lm202_odBoxOk 3 ⟨193, 201, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_41 :
    lm202_odBoxOk 3 ⟨201, 217, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_42 :
    lm202_odBoxOk 3 ⟨217, 233, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_43 :
    lm202_odBoxOk 3 ⟨233, 249, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_44 :
    lm202_odBoxOk 3 ⟨249, 265, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_45 :
    lm202_odBoxOk 3 ⟨265, 281, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_46 :
    lm202_odBoxOk 3 ⟨281, 297, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_47 :
    lm202_odBoxOk 3 ⟨297, 329, 16, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_48 :
    lm202_odBoxOk 3 ⟨329, 361, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_49 :
    lm202_odBoxOk 3 ⟨361, 393, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_50 :
    lm202_odBoxOk 3 ⟨393, 425, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_51 :
    lm202_odBoxOk 3 ⟨425, 457, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_52 :
    lm202_odBoxOk 3 ⟨457, 489, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_53 :
    lm202_odBoxOk 3 ⟨489, 521, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_54 :
    lm202_odBoxOk 3 ⟨521, 585, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od3_55 :
    lm202_odBoxOk 3 ⟨585, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 3
      40 1 4 1 lm202_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od3_55 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
