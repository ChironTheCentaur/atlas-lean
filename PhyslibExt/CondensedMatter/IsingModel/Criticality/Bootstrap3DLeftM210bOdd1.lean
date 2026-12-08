/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5045, 0.5060] x [1.09625, 1.1025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `lm210b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210b_od1_0 :
    lm210b_odBoxOk 1 ⟨16, 17, 8, 38, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm210b_od1_1 :
    lm210b_odBoxOk 1 ⟨17, 18, 8, 38, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm210b_od1_2 :
    lm210b_odBoxOk 1 ⟨36, 37, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210b_od1_3 :
    lm210b_odBoxOk 1 ⟨37, 38, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210b_od1_4 :
    lm210b_odBoxOk 1 ⟨38, 39, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210b_od1_5 :
    lm210b_odBoxOk 1 ⟨39, 40, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm210b_od1_6 :
    lm210b_odBoxOk 1 ⟨40, 41, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_7 :
    lm210b_odBoxOk 1 ⟨41, 42, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_8 :
    lm210b_odBoxOk 1 ⟨42, 43, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_9 :
    lm210b_odBoxOk 1 ⟨43, 44, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_10 :
    lm210b_odBoxOk 1 ⟨44, 45, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_11 :
    lm210b_odBoxOk 1 ⟨45, 47, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_12 :
    lm210b_odBoxOk 1 ⟨47, 49, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_13 :
    lm210b_odBoxOk 1 ⟨49, 51, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_14 :
    lm210b_odBoxOk 1 ⟨51, 53, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_15 :
    lm210b_odBoxOk 1 ⟨53, 55, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_16 :
    lm210b_odBoxOk 1 ⟨55, 57, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_17 :
    lm210b_odBoxOk 1 ⟨57, 59, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_18 :
    lm210b_odBoxOk 1 ⟨59, 63, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_19 :
    lm210b_odBoxOk 1 ⟨63, 67, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_20 :
    lm210b_odBoxOk 1 ⟨67, 71, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_21 :
    lm210b_odBoxOk 1 ⟨71, 75, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_22 :
    lm210b_odBoxOk 1 ⟨75, 79, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_23 :
    lm210b_odBoxOk 1 ⟨79, 83, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_24 :
    lm210b_odBoxOk 1 ⟨83, 87, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_25 :
    lm210b_odBoxOk 1 ⟨87, 91, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_26 :
    lm210b_odBoxOk 1 ⟨91, 95, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_27 :
    lm210b_odBoxOk 1 ⟨95, 99, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_28 :
    lm210b_odBoxOk 1 ⟨99, 103, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_29 :
    lm210b_odBoxOk 1 ⟨103, 107, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_30 :
    lm210b_odBoxOk 1 ⟨107, 111, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_31 :
    lm210b_odBoxOk 1 ⟨111, 115, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_32 :
    lm210b_odBoxOk 1 ⟨115, 119, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_33 :
    lm210b_odBoxOk 1 ⟨119, 123, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_34 :
    lm210b_odBoxOk 1 ⟨123, 127, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_35 :
    lm210b_odBoxOk 1 ⟨127, 131, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_36 :
    lm210b_odBoxOk 1 ⟨131, 135, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_37 :
    lm210b_odBoxOk 1 ⟨135, 139, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_38 :
    lm210b_odBoxOk 1 ⟨139, 143, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_39 :
    lm210b_odBoxOk 1 ⟨143, 147, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_40 :
    lm210b_odBoxOk 1 ⟨147, 151, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_41 :
    lm210b_odBoxOk 1 ⟨151, 155, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_42 :
    lm210b_odBoxOk 1 ⟨155, 163, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_43 :
    lm210b_odBoxOk 1 ⟨163, 171, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_44 :
    lm210b_odBoxOk 1 ⟨171, 179, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_45 :
    lm210b_odBoxOk 1 ⟨179, 187, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_46 :
    lm210b_odBoxOk 1 ⟨187, 195, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_47 :
    lm210b_odBoxOk 1 ⟨195, 211, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_48 :
    lm210b_odBoxOk 1 ⟨211, 227, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_49 :
    lm210b_odBoxOk 1 ⟨227, 243, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_50 :
    lm210b_odBoxOk 1 ⟨243, 259, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_51 :
    lm210b_odBoxOk 1 ⟨259, 275, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_52 :
    lm210b_odBoxOk 1 ⟨275, 291, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_53 :
    lm210b_odBoxOk 1 ⟨291, 323, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_54 :
    lm210b_odBoxOk 1 ⟨323, 355, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_55 :
    lm210b_odBoxOk 1 ⟨355, 387, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_56 :
    lm210b_odBoxOk 1 ⟨387, 419, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_57 :
    lm210b_odBoxOk 1 ⟨419, 451, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_58 :
    lm210b_odBoxOk 1 ⟨451, 483, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_59 :
    lm210b_odBoxOk 1 ⟨483, 515, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_60 :
    lm210b_odBoxOk 1 ⟨515, 579, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210b_od1_61 :
    lm210b_odBoxOk 1 ⟨579, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm210b_od1_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_pPos lm210b_pNeg
      lm210b_pPosCol lm210b_pNegCol 2018 2024 4385 4410 4000 1
      40 1 2 1 lm210b_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210b_od1_61 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
