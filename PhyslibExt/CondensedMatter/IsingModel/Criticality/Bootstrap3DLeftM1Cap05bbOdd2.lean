/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap05bbCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.501875, 0.5030] x [1.147375, 1.1500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm1Cap05bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap05bb_od2_0 :
    lm1Cap05bb_odBoxOk 2 ⟨48, 49, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_1 :
    lm1Cap05bb_odBoxOk 2 ⟨49, 50, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_2 :
    lm1Cap05bb_odBoxOk 2 ⟨50, 51, 16, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_3 :
    lm1Cap05bb_odBoxOk 2 ⟨102, 103, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_4 :
    lm1Cap05bb_odBoxOk 2 ⟨206, 207, 64, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_5 :
    lm1Cap05bb_odBoxOk 2 ⟨207, 208, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_6 :
    lm1Cap05bb_odBoxOk 2 ⟨208, 209, 64, 37, 17, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_7 :
    lm1Cap05bb_odBoxOk 2 ⟨209, 210, 64, 37, 14, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_8 :
    lm1Cap05bb_odBoxOk 2 ⟨105, 106, 32, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_9 :
    lm1Cap05bb_odBoxOk 2 ⟨106, 107, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_10 :
    lm1Cap05bb_odBoxOk 2 ⟨107, 109, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_11 :
    lm1Cap05bb_odBoxOk 2 ⟨109, 111, 32, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_12 :
    lm1Cap05bb_odBoxOk 2 ⟨111, 113, 32, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_13 :
    lm1Cap05bb_odBoxOk 2 ⟨113, 115, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_14 :
    lm1Cap05bb_odBoxOk 2 ⟨115, 117, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_15 :
    lm1Cap05bb_odBoxOk 2 ⟨117, 119, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_16 :
    lm1Cap05bb_odBoxOk 2 ⟨119, 121, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_17 :
    lm1Cap05bb_odBoxOk 2 ⟨121, 125, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_18 :
    lm1Cap05bb_odBoxOk 2 ⟨125, 129, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_19 :
    lm1Cap05bb_odBoxOk 2 ⟨129, 133, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_20 :
    lm1Cap05bb_odBoxOk 2 ⟨133, 137, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_21 :
    lm1Cap05bb_odBoxOk 2 ⟨137, 141, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_22 :
    lm1Cap05bb_odBoxOk 2 ⟨141, 145, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_23 :
    lm1Cap05bb_odBoxOk 2 ⟨145, 149, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_24 :
    lm1Cap05bb_odBoxOk 2 ⟨149, 151, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_25 :
    lm1Cap05bb_odBoxOk 2 ⟨151, 153, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_26 :
    lm1Cap05bb_odBoxOk 2 ⟨153, 155, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_27 :
    lm1Cap05bb_odBoxOk 2 ⟨155, 157, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_28 :
    lm1Cap05bb_odBoxOk 2 ⟨157, 159, 32, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_29 :
    lm1Cap05bb_odBoxOk 2 ⟨159, 160, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_30 :
    lm1Cap05bb_odBoxOk 2 ⟨160, 161, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_31 :
    lm1Cap05bb_odBoxOk 2 ⟨161, 162, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_32 :
    lm1Cap05bb_odBoxOk 2 ⟨162, 163, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_33 :
    lm1Cap05bb_odBoxOk 2 ⟨163, 164, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_34 :
    lm1Cap05bb_odBoxOk 2 ⟨82, 83, 16, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_35 :
    lm1Cap05bb_odBoxOk 2 ⟨83, 84, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_36 :
    lm1Cap05bb_odBoxOk 2 ⟨84, 85, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_37 :
    lm1Cap05bb_odBoxOk 2 ⟨85, 86, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_38 :
    lm1Cap05bb_odBoxOk 2 ⟨43, 44, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_39 :
    lm1Cap05bb_odBoxOk 2 ⟨44, 45, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_40 :
    lm1Cap05bb_odBoxOk 2 ⟨45, 46, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_41 :
    lm1Cap05bb_odBoxOk 2 ⟨46, 47, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_42 :
    lm1Cap05bb_odBoxOk 2 ⟨47, 49, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_43 :
    lm1Cap05bb_odBoxOk 2 ⟨49, 51, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_44 :
    lm1Cap05bb_odBoxOk 2 ⟨51, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_45 :
    lm1Cap05bb_odBoxOk 2 ⟨53, 55, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_46 :
    lm1Cap05bb_odBoxOk 2 ⟨55, 57, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_47 :
    lm1Cap05bb_odBoxOk 2 ⟨57, 59, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_48 :
    lm1Cap05bb_odBoxOk 2 ⟨59, 63, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_49 :
    lm1Cap05bb_odBoxOk 2 ⟨63, 67, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_50 :
    lm1Cap05bb_odBoxOk 2 ⟨67, 71, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_51 :
    lm1Cap05bb_odBoxOk 2 ⟨71, 75, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_52 :
    lm1Cap05bb_odBoxOk 2 ⟨75, 79, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_53 :
    lm1Cap05bb_odBoxOk 2 ⟨79, 83, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_54 :
    lm1Cap05bb_odBoxOk 2 ⟨83, 87, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_55 :
    lm1Cap05bb_odBoxOk 2 ⟨87, 91, 8, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_56 :
    lm1Cap05bb_odBoxOk 2 ⟨91, 99, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_57 :
    lm1Cap05bb_odBoxOk 2 ⟨99, 107, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_58 :
    lm1Cap05bb_odBoxOk 2 ⟨107, 115, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_59 :
    lm1Cap05bb_odBoxOk 2 ⟨115, 123, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_60 :
    lm1Cap05bb_odBoxOk 2 ⟨123, 131, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_61 :
    lm1Cap05bb_odBoxOk 2 ⟨131, 139, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_62 :
    lm1Cap05bb_odBoxOk 2 ⟨139, 147, 8, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_63 :
    lm1Cap05bb_odBoxOk 2 ⟨147, 155, 8, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_64 :
    lm1Cap05bb_odBoxOk 2 ⟨155, 163, 8, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_65 :
    lm1Cap05bb_odBoxOk 2 ⟨163, 179, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_66 :
    lm1Cap05bb_odBoxOk 2 ⟨179, 195, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_67 :
    lm1Cap05bb_odBoxOk 2 ⟨195, 211, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_68 :
    lm1Cap05bb_odBoxOk 2 ⟨211, 227, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_69 :
    lm1Cap05bb_odBoxOk 2 ⟨227, 243, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_70 :
    lm1Cap05bb_odBoxOk 2 ⟨243, 259, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_71 :
    lm1Cap05bb_odBoxOk 2 ⟨259, 275, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_72 :
    lm1Cap05bb_odBoxOk 2 ⟨275, 291, 8, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od2_73 :
    lm1Cap05bb_odBoxOk 2 ⟨291, 320, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 2
      40 1 3 1 lm1Cap05bb_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od2_73 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
