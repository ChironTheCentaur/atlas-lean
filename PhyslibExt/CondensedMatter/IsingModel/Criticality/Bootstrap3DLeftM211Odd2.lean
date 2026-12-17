/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM211Core

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5045, 0.5060] x [1.1025, 1.1150]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm211` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm211_od2_0 :
    lm211_odBoxOk 2 ⟨24, 25, 8, 37, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm211_od2_1 :
    lm211_odBoxOk 2 ⟨50, 51, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm211_od2_2 :
    lm211_odBoxOk 2 ⟨51, 52, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm211_od2_3 :
    lm211_odBoxOk 2 ⟨52, 53, 16, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm211_od2_4 :
    lm211_odBoxOk 2 ⟨53, 54, 16, 37, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm211_od2_5 :
    lm211_odBoxOk 2 ⟨54, 55, 16, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm211_od2_6 :
    lm211_odBoxOk 2 ⟨55, 56, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm211_od2_7 :
    lm211_odBoxOk 2 ⟨56, 57, 16, 37, 13, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_8 :
    lm211_odBoxOk 2 ⟨57, 58, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_9 :
    lm211_odBoxOk 2 ⟨58, 59, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_10 :
    lm211_odBoxOk 2 ⟨59, 60, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_11 :
    lm211_odBoxOk 2 ⟨60, 61, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_12 :
    lm211_odBoxOk 2 ⟨61, 62, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_13 :
    lm211_odBoxOk 2 ⟨62, 63, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_14 :
    lm211_odBoxOk 2 ⟨63, 64, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_15 :
    lm211_odBoxOk 2 ⟨64, 65, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_16 :
    lm211_odBoxOk 2 ⟨65, 67, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_17 :
    lm211_odBoxOk 2 ⟨67, 69, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_18 :
    lm211_odBoxOk 2 ⟨69, 70, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_19 :
    lm211_odBoxOk 2 ⟨70, 71, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_20 :
    lm211_odBoxOk 2 ⟨71, 72, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_21 :
    lm211_odBoxOk 2 ⟨72, 73, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_22 :
    lm211_odBoxOk 2 ⟨73, 74, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_23 :
    lm211_odBoxOk 2 ⟨74, 75, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_24 :
    lm211_odBoxOk 2 ⟨75, 76, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_25 :
    lm211_odBoxOk 2 ⟨76, 77, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_26 :
    lm211_odBoxOk 2 ⟨77, 78, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_27 :
    lm211_odBoxOk 2 ⟨78, 79, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_28 :
    lm211_odBoxOk 2 ⟨79, 80, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_29 :
    lm211_odBoxOk 2 ⟨80, 81, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_30 :
    lm211_odBoxOk 2 ⟨81, 83, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_31 :
    lm211_odBoxOk 2 ⟨83, 85, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_32 :
    lm211_odBoxOk 2 ⟨85, 87, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_33 :
    lm211_odBoxOk 2 ⟨87, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_34 :
    lm211_odBoxOk 2 ⟨89, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_35 :
    lm211_odBoxOk 2 ⟨91, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_36 :
    lm211_odBoxOk 2 ⟨93, 95, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_37 :
    lm211_odBoxOk 2 ⟨95, 99, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_38 :
    lm211_odBoxOk 2 ⟨99, 103, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_39 :
    lm211_odBoxOk 2 ⟨103, 107, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_40 :
    lm211_odBoxOk 2 ⟨107, 111, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_41 :
    lm211_odBoxOk 2 ⟨111, 115, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_42 :
    lm211_odBoxOk 2 ⟨115, 119, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_43 :
    lm211_odBoxOk 2 ⟨119, 123, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_44 :
    lm211_odBoxOk 2 ⟨123, 131, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_45 :
    lm211_odBoxOk 2 ⟨131, 139, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_46 :
    lm211_odBoxOk 2 ⟨139, 147, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_47 :
    lm211_odBoxOk 2 ⟨147, 155, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_48 :
    lm211_odBoxOk 2 ⟨155, 163, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_49 :
    lm211_odBoxOk 2 ⟨163, 171, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_50 :
    lm211_odBoxOk 2 ⟨171, 179, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_51 :
    lm211_odBoxOk 2 ⟨179, 187, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_52 :
    lm211_odBoxOk 2 ⟨187, 195, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_53 :
    lm211_odBoxOk 2 ⟨195, 211, 16, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_54 :
    lm211_odBoxOk 2 ⟨211, 227, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_55 :
    lm211_odBoxOk 2 ⟨227, 243, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_56 :
    lm211_odBoxOk 2 ⟨243, 259, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_57 :
    lm211_odBoxOk 2 ⟨259, 275, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_58 :
    lm211_odBoxOk 2 ⟨275, 291, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_59 :
    lm211_odBoxOk 2 ⟨291, 307, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_60 :
    lm211_odBoxOk 2 ⟨307, 323, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_61 :
    lm211_odBoxOk 2 ⟨323, 339, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_62 :
    lm211_odBoxOk 2 ⟨339, 355, 16, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_63 :
    lm211_odBoxOk 2 ⟨355, 387, 16, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_64 :
    lm211_odBoxOk 2 ⟨387, 419, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_65 :
    lm211_odBoxOk 2 ⟨419, 451, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_66 :
    lm211_odBoxOk 2 ⟨451, 483, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_67 :
    lm211_odBoxOk 2 ⟨483, 515, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_68 :
    lm211_odBoxOk 2 ⟨515, 547, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_69 :
    lm211_odBoxOk 2 ⟨547, 579, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_70 :
    lm211_odBoxOk 2 ⟨1158, 1219, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od2_71 :
    lm211_odBoxOk 2 ⟨1219, 1280, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm211_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm211_pPos lm211_pNeg
      lm211_pPosCol lm211_pNegCol 1009 1012 2205 2230 2000 2
      40 1 3 1 lm211_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od2_71 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
