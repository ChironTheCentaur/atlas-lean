/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Core

/-!
# Mixed Odd Continuum Chunk 3 for `[0.501828125, 0.501875] x [1.0905, 1.1055]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `lm1CapSl0` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl0_od3_0 :
    lm1CapSl0_odBoxOk 3 ⟨64, 65, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_1 :
    lm1CapSl0_odBoxOk 3 ⟨65, 66, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_2 :
    lm1CapSl0_odBoxOk 3 ⟨66, 67, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_3 :
    lm1CapSl0_odBoxOk 3 ⟨67, 68, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_4 :
    lm1CapSl0_odBoxOk 3 ⟨68, 69, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_5 :
    lm1CapSl0_odBoxOk 3 ⟨69, 70, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_6 :
    lm1CapSl0_odBoxOk 3 ⟨70, 71, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_7 :
    lm1CapSl0_odBoxOk 3 ⟨71, 72, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_8 :
    lm1CapSl0_odBoxOk 3 ⟨72, 73, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_9 :
    lm1CapSl0_odBoxOk 3 ⟨73, 74, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_10 :
    lm1CapSl0_odBoxOk 3 ⟨74, 75, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_11 :
    lm1CapSl0_odBoxOk 3 ⟨75, 76, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_12 :
    lm1CapSl0_odBoxOk 3 ⟨76, 77, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_13 :
    lm1CapSl0_odBoxOk 3 ⟨77, 79, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_14 :
    lm1CapSl0_odBoxOk 3 ⟨79, 81, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_15 :
    lm1CapSl0_odBoxOk 3 ⟨81, 83, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_16 :
    lm1CapSl0_odBoxOk 3 ⟨83, 85, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_17 :
    lm1CapSl0_odBoxOk 3 ⟨85, 87, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_18 :
    lm1CapSl0_odBoxOk 3 ⟨87, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_19 :
    lm1CapSl0_odBoxOk 3 ⟨89, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_20 :
    lm1CapSl0_odBoxOk 3 ⟨91, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_21 :
    lm1CapSl0_odBoxOk 3 ⟨93, 97, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_22 :
    lm1CapSl0_odBoxOk 3 ⟨97, 101, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_23 :
    lm1CapSl0_odBoxOk 3 ⟨101, 105, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_24 :
    lm1CapSl0_odBoxOk 3 ⟨105, 109, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_25 :
    lm1CapSl0_odBoxOk 3 ⟨109, 113, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_26 :
    lm1CapSl0_odBoxOk 3 ⟨113, 117, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_27 :
    lm1CapSl0_odBoxOk 3 ⟨117, 121, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_28 :
    lm1CapSl0_odBoxOk 3 ⟨121, 125, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_29 :
    lm1CapSl0_odBoxOk 3 ⟨125, 129, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_30 :
    lm1CapSl0_odBoxOk 3 ⟨129, 133, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_31 :
    lm1CapSl0_odBoxOk 3 ⟨133, 137, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_32 :
    lm1CapSl0_odBoxOk 3 ⟨137, 141, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_33 :
    lm1CapSl0_odBoxOk 3 ⟨141, 145, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_34 :
    lm1CapSl0_odBoxOk 3 ⟨145, 153, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_35 :
    lm1CapSl0_odBoxOk 3 ⟨153, 161, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_36 :
    lm1CapSl0_odBoxOk 3 ⟨161, 169, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_37 :
    lm1CapSl0_odBoxOk 3 ⟨169, 177, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_38 :
    lm1CapSl0_odBoxOk 3 ⟨177, 185, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_39 :
    lm1CapSl0_odBoxOk 3 ⟨185, 193, 16, 29, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_40 :
    lm1CapSl0_odBoxOk 3 ⟨193, 209, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_41 :
    lm1CapSl0_odBoxOk 3 ⟨209, 225, 16, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_42 :
    lm1CapSl0_odBoxOk 3 ⟨225, 241, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_43 :
    lm1CapSl0_odBoxOk 3 ⟨241, 257, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_44 :
    lm1CapSl0_odBoxOk 3 ⟨257, 273, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_45 :
    lm1CapSl0_odBoxOk 3 ⟨273, 289, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_46 :
    lm1CapSl0_odBoxOk 3 ⟨289, 321, 16, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_47 :
    lm1CapSl0_odBoxOk 3 ⟨321, 353, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_48 :
    lm1CapSl0_odBoxOk 3 ⟨353, 385, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_49 :
    lm1CapSl0_odBoxOk 3 ⟨385, 417, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_50 :
    lm1CapSl0_odBoxOk 3 ⟨417, 449, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_51 :
    lm1CapSl0_odBoxOk 3 ⟨449, 481, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_52 :
    lm1CapSl0_odBoxOk 3 ⟨481, 513, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_53 :
    lm1CapSl0_odBoxOk 3 ⟨513, 577, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od3_54 :
    lm1CapSl0_odBoxOk 3 ⟨577, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl0_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_pPos lm1CapSl0_pNeg
      lm1CapSl0_pPosCol lm1CapSl0_pNegCol 32117 32120 69792 70752 64000 3
      40 1 4 1 lm1CapSl0_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od3_54 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
