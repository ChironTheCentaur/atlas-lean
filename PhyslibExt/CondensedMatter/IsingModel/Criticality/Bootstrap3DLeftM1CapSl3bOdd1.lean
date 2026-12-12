/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3bCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.501828125, 0.501875] x [1.1450, 1.1500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `lm1CapSl3b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3b_od1_0 :
    lm1CapSl3b_odBoxOk 1 ⟨16, 17, 8, 38, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_1 :
    lm1CapSl3b_odBoxOk 1 ⟨34, 35, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_2 :
    lm1CapSl3b_odBoxOk 1 ⟨35, 36, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_3 :
    lm1CapSl3b_odBoxOk 1 ⟨36, 37, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_4 :
    lm1CapSl3b_odBoxOk 1 ⟨37, 38, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_5 :
    lm1CapSl3b_odBoxOk 1 ⟨38, 39, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_6 :
    lm1CapSl3b_odBoxOk 1 ⟨39, 40, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_7 :
    lm1CapSl3b_odBoxOk 1 ⟨40, 41, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_8 :
    lm1CapSl3b_odBoxOk 1 ⟨41, 42, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_9 :
    lm1CapSl3b_odBoxOk 1 ⟨42, 43, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_10 :
    lm1CapSl3b_odBoxOk 1 ⟨43, 44, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_11 :
    lm1CapSl3b_odBoxOk 1 ⟨44, 45, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_12 :
    lm1CapSl3b_odBoxOk 1 ⟨45, 46, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_13 :
    lm1CapSl3b_odBoxOk 1 ⟨46, 47, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_14 :
    lm1CapSl3b_odBoxOk 1 ⟨47, 49, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_15 :
    lm1CapSl3b_odBoxOk 1 ⟨49, 51, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_16 :
    lm1CapSl3b_odBoxOk 1 ⟨51, 53, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_17 :
    lm1CapSl3b_odBoxOk 1 ⟨53, 55, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_18 :
    lm1CapSl3b_odBoxOk 1 ⟨55, 57, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_19 :
    lm1CapSl3b_odBoxOk 1 ⟨57, 59, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_20 :
    lm1CapSl3b_odBoxOk 1 ⟨59, 61, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_21 :
    lm1CapSl3b_odBoxOk 1 ⟨61, 63, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_22 :
    lm1CapSl3b_odBoxOk 1 ⟨63, 65, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_23 :
    lm1CapSl3b_odBoxOk 1 ⟨65, 69, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_24 :
    lm1CapSl3b_odBoxOk 1 ⟨69, 73, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_25 :
    lm1CapSl3b_odBoxOk 1 ⟨73, 77, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_26 :
    lm1CapSl3b_odBoxOk 1 ⟨77, 81, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_27 :
    lm1CapSl3b_odBoxOk 1 ⟨81, 85, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_28 :
    lm1CapSl3b_odBoxOk 1 ⟨85, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_29 :
    lm1CapSl3b_odBoxOk 1 ⟨89, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_30 :
    lm1CapSl3b_odBoxOk 1 ⟨93, 97, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_31 :
    lm1CapSl3b_odBoxOk 1 ⟨97, 101, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_32 :
    lm1CapSl3b_odBoxOk 1 ⟨101, 105, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_33 :
    lm1CapSl3b_odBoxOk 1 ⟨105, 109, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_34 :
    lm1CapSl3b_odBoxOk 1 ⟨109, 113, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_35 :
    lm1CapSl3b_odBoxOk 1 ⟨113, 117, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_36 :
    lm1CapSl3b_odBoxOk 1 ⟨117, 121, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_37 :
    lm1CapSl3b_odBoxOk 1 ⟨121, 125, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_38 :
    lm1CapSl3b_odBoxOk 1 ⟨125, 129, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_39 :
    lm1CapSl3b_odBoxOk 1 ⟨129, 133, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_40 :
    lm1CapSl3b_odBoxOk 1 ⟨133, 137, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_41 :
    lm1CapSl3b_odBoxOk 1 ⟨137, 141, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_42 :
    lm1CapSl3b_odBoxOk 1 ⟨141, 145, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_43 :
    lm1CapSl3b_odBoxOk 1 ⟨145, 153, 16, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_44 :
    lm1CapSl3b_odBoxOk 1 ⟨153, 161, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_45 :
    lm1CapSl3b_odBoxOk 1 ⟨161, 169, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_46 :
    lm1CapSl3b_odBoxOk 1 ⟨169, 177, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_47 :
    lm1CapSl3b_odBoxOk 1 ⟨177, 185, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_48 :
    lm1CapSl3b_odBoxOk 1 ⟨185, 193, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_49 :
    lm1CapSl3b_odBoxOk 1 ⟨193, 209, 16, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_50 :
    lm1CapSl3b_odBoxOk 1 ⟨209, 225, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_51 :
    lm1CapSl3b_odBoxOk 1 ⟨225, 241, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_52 :
    lm1CapSl3b_odBoxOk 1 ⟨241, 257, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_53 :
    lm1CapSl3b_odBoxOk 1 ⟨257, 273, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_54 :
    lm1CapSl3b_odBoxOk 1 ⟨273, 289, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_55 :
    lm1CapSl3b_odBoxOk 1 ⟨289, 321, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_56 :
    lm1CapSl3b_odBoxOk 1 ⟨321, 353, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_57 :
    lm1CapSl3b_odBoxOk 1 ⟨353, 385, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_58 :
    lm1CapSl3b_odBoxOk 1 ⟨385, 417, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_59 :
    lm1CapSl3b_odBoxOk 1 ⟨417, 449, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_60 :
    lm1CapSl3b_odBoxOk 1 ⟨449, 481, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_61 :
    lm1CapSl3b_odBoxOk 1 ⟨481, 513, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_62 :
    lm1CapSl3b_odBoxOk 1 ⟨513, 577, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3b_od1_63 :
    lm1CapSl3b_odBoxOk 1 ⟨577, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl3b_od1_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3b_pPos lm1CapSl3b_pNeg
      lm1CapSl3b_pPosCol lm1CapSl3b_pNegCol 32117 32120 73280 73600 64000 1
      40 1 2 1 lm1CapSl3b_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3b_od1_63 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
