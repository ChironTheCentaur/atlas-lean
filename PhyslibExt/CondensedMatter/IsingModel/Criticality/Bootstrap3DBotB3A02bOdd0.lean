/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A02bCore

/-!
# Mixed Odd Chunk 0 for `[0.517,0.5184]x[1.215,1.218]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `b3a_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_02b_od0_0 :
    b3a_02b_odBoxOk 0
      ⟨48, 49, 16, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_1 :
    b3a_02b_odBoxOk 0
      ⟨49, 50, 16, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_2 :
    b3a_02b_odBoxOk 0
      ⟨25, 26, 8, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_3 :
    b3a_02b_odBoxOk 0
      ⟨26, 27, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_4 :
    b3a_02b_odBoxOk 0
      ⟨27, 28, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_5 :
    b3a_02b_odBoxOk 0
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_6 :
    b3a_02b_odBoxOk 0
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_7 :
    b3a_02b_odBoxOk 0
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_8 :
    b3a_02b_odBoxOk 0
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_9 :
    b3a_02b_odBoxOk 0
      ⟨32, 33, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_10 :
    b3a_02b_odBoxOk 0
      ⟨33, 34, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_11 :
    b3a_02b_odBoxOk 0
      ⟨34, 35, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_12 :
    b3a_02b_odBoxOk 0
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_13 :
    b3a_02b_odBoxOk 0
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_14 :
    b3a_02b_odBoxOk 0
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_15 :
    b3a_02b_odBoxOk 0
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_16 :
    b3a_02b_odBoxOk 0
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_17 :
    b3a_02b_odBoxOk 0
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_18 :
    b3a_02b_odBoxOk 0
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_19 :
    b3a_02b_odBoxOk 0
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_20 :
    b3a_02b_odBoxOk 0
      ⟨43, 44, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_21 :
    b3a_02b_odBoxOk 0
      ⟨44, 45, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_22 :
    b3a_02b_odBoxOk 0
      ⟨45, 46, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_23 :
    b3a_02b_odBoxOk 0
      ⟨46, 47, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_24 :
    b3a_02b_odBoxOk 0
      ⟨47, 49, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_25 :
    b3a_02b_odBoxOk 0
      ⟨49, 51, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_26 :
    b3a_02b_odBoxOk 0
      ⟨51, 53, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_27 :
    b3a_02b_odBoxOk 0
      ⟨53, 55, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_28 :
    b3a_02b_odBoxOk 0
      ⟨55, 57, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_29 :
    b3a_02b_odBoxOk 0
      ⟨57, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_30 :
    b3a_02b_odBoxOk 0
      ⟨59, 61, 8, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_31 :
    b3a_02b_odBoxOk 0
      ⟨61, 63, 8, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_32 :
    b3a_02b_odBoxOk 0
      ⟨63, 65, 8, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_33 :
    b3a_02b_odBoxOk 0
      ⟨65, 67, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_34 :
    b3a_02b_odBoxOk 0
      ⟨67, 69, 8, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_35 :
    b3a_02b_odBoxOk 0
      ⟨69, 71, 8, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_36 :
    b3a_02b_odBoxOk 0
      ⟨71, 75, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_37 :
    b3a_02b_odBoxOk 0
      ⟨75, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_38 :
    b3a_02b_odBoxOk 0
      ⟨79, 83, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_39 :
    b3a_02b_odBoxOk 0
      ⟨83, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_40 :
    b3a_02b_odBoxOk 0
      ⟨87, 91, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_41 :
    b3a_02b_odBoxOk 0
      ⟨91, 95, 8, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_42 :
    b3a_02b_odBoxOk 0
      ⟨95, 99, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_43 :
    b3a_02b_odBoxOk 0
      ⟨99, 103, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_44 :
    b3a_02b_odBoxOk 0
      ⟨103, 107, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_45 :
    b3a_02b_odBoxOk 0
      ⟨107, 111, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_46 :
    b3a_02b_odBoxOk 0
      ⟨111, 115, 8, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_47 :
    b3a_02b_odBoxOk 0
      ⟨115, 123, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_48 :
    b3a_02b_odBoxOk 0
      ⟨123, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_49 :
    b3a_02b_odBoxOk 0
      ⟨131, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_50 :
    b3a_02b_odBoxOk 0
      ⟨139, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_51 :
    b3a_02b_odBoxOk 0
      ⟨147, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_52 :
    b3a_02b_odBoxOk 0
      ⟨155, 163, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_53 :
    b3a_02b_odBoxOk 0
      ⟨163, 171, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_54 :
    b3a_02b_odBoxOk 0
      ⟨171, 179, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_55 :
    b3a_02b_odBoxOk 0
      ⟨179, 187, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_56 :
    b3a_02b_odBoxOk 0
      ⟨187, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_57 :
    b3a_02b_odBoxOk 0
      ⟨195, 211, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_58 :
    b3a_02b_odBoxOk 0
      ⟨211, 227, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_59 :
    b3a_02b_odBoxOk 0
      ⟨227, 243, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_60 :
    b3a_02b_odBoxOk 0
      ⟨243, 259, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_61 :
    b3a_02b_odBoxOk 0
      ⟨259, 275, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_62 :
    b3a_02b_odBoxOk 0
      ⟨275, 291, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_63 :
    b3a_02b_odBoxOk 0
      ⟨291, 307, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_64 :
    b3a_02b_odBoxOk 0
      ⟨307, 323, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_65 :
    b3a_02b_odBoxOk 0
      ⟨323, 339, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_66 :
    b3a_02b_odBoxOk 0
      ⟨339, 371, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02b_od0_67 :
    b3a_02b_odBoxOk 0
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_02b_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_02b_pPos b3a_02b_pNeg b3a_02b_pPosCol b3a_02b_pNegCol
      2585 2592 6075 6090 5000 0
      48 1 3 1 b3a_02b_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02b_od0_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
