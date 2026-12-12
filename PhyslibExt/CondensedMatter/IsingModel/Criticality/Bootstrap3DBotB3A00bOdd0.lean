/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A00bCore

/-!
# Mixed Odd Chunk 0 for `[0.517,0.5184]x[1.203,1.206]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `b3a_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_00b_od0_0 :
    b3a_00b_odBoxOk 0
      ⟨48, 49, 16, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_1 :
    b3a_00b_odBoxOk 0
      ⟨49, 50, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_2 :
    b3a_00b_odBoxOk 0
      ⟨25, 26, 8, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_3 :
    b3a_00b_odBoxOk 0
      ⟨26, 27, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_4 :
    b3a_00b_odBoxOk 0
      ⟨27, 28, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_5 :
    b3a_00b_odBoxOk 0
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_6 :
    b3a_00b_odBoxOk 0
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_7 :
    b3a_00b_odBoxOk 0
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_8 :
    b3a_00b_odBoxOk 0
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_9 :
    b3a_00b_odBoxOk 0
      ⟨32, 33, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_10 :
    b3a_00b_odBoxOk 0
      ⟨33, 34, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_11 :
    b3a_00b_odBoxOk 0
      ⟨34, 35, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_12 :
    b3a_00b_odBoxOk 0
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_13 :
    b3a_00b_odBoxOk 0
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_14 :
    b3a_00b_odBoxOk 0
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_15 :
    b3a_00b_odBoxOk 0
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_16 :
    b3a_00b_odBoxOk 0
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_17 :
    b3a_00b_odBoxOk 0
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_18 :
    b3a_00b_odBoxOk 0
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_19 :
    b3a_00b_odBoxOk 0
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_20 :
    b3a_00b_odBoxOk 0
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_21 :
    b3a_00b_odBoxOk 0
      ⟨44, 45, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_22 :
    b3a_00b_odBoxOk 0
      ⟨45, 46, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_23 :
    b3a_00b_odBoxOk 0
      ⟨23, 24, 4, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_24 :
    b3a_00b_odBoxOk 0
      ⟨24, 25, 4, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_25 :
    b3a_00b_odBoxOk 0
      ⟨25, 26, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_26 :
    b3a_00b_odBoxOk 0
      ⟨26, 27, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_27 :
    b3a_00b_odBoxOk 0
      ⟨27, 28, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_28 :
    b3a_00b_odBoxOk 0
      ⟨28, 29, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_29 :
    b3a_00b_odBoxOk 0
      ⟨29, 30, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_30 :
    b3a_00b_odBoxOk 0
      ⟨30, 31, 4, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_31 :
    b3a_00b_odBoxOk 0
      ⟨31, 32, 4, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_32 :
    b3a_00b_odBoxOk 0
      ⟨32, 33, 4, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_33 :
    b3a_00b_odBoxOk 0
      ⟨33, 34, 4, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_34 :
    b3a_00b_odBoxOk 0
      ⟨34, 35, 4, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_35 :
    b3a_00b_odBoxOk 0
      ⟨35, 37, 4, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_36 :
    b3a_00b_odBoxOk 0
      ⟨37, 39, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_37 :
    b3a_00b_odBoxOk 0
      ⟨39, 41, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_38 :
    b3a_00b_odBoxOk 0
      ⟨41, 43, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_39 :
    b3a_00b_odBoxOk 0
      ⟨43, 45, 4, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_40 :
    b3a_00b_odBoxOk 0
      ⟨45, 47, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_41 :
    b3a_00b_odBoxOk 0
      ⟨47, 49, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_42 :
    b3a_00b_odBoxOk 0
      ⟨49, 51, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_43 :
    b3a_00b_odBoxOk 0
      ⟨51, 53, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_44 :
    b3a_00b_odBoxOk 0
      ⟨53, 55, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_45 :
    b3a_00b_odBoxOk 0
      ⟨55, 57, 4, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_46 :
    b3a_00b_odBoxOk 0
      ⟨57, 61, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_47 :
    b3a_00b_odBoxOk 0
      ⟨61, 65, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_48 :
    b3a_00b_odBoxOk 0
      ⟨65, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_49 :
    b3a_00b_odBoxOk 0
      ⟨69, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_50 :
    b3a_00b_odBoxOk 0
      ⟨73, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_51 :
    b3a_00b_odBoxOk 0
      ⟨77, 81, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_52 :
    b3a_00b_odBoxOk 0
      ⟨81, 85, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_53 :
    b3a_00b_odBoxOk 0
      ⟨85, 89, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_54 :
    b3a_00b_odBoxOk 0
      ⟨89, 93, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_55 :
    b3a_00b_odBoxOk 0
      ⟨93, 97, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_56 :
    b3a_00b_odBoxOk 0
      ⟨97, 105, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_57 :
    b3a_00b_odBoxOk 0
      ⟨105, 113, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_58 :
    b3a_00b_odBoxOk 0
      ⟨113, 121, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_59 :
    b3a_00b_odBoxOk 0
      ⟨121, 129, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_60 :
    b3a_00b_odBoxOk 0
      ⟨129, 137, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_61 :
    b3a_00b_odBoxOk 0
      ⟨137, 145, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_62 :
    b3a_00b_odBoxOk 0
      ⟨145, 153, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_63 :
    b3a_00b_odBoxOk 0
      ⟨153, 161, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_64 :
    b3a_00b_odBoxOk 0
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_65 :
    b3a_00b_odBoxOk 0
      ⟨169, 185, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00b_od0_66 :
    b3a_00b_odBoxOk 0
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_00b_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00b_pPos b3a_00b_pNeg b3a_00b_pPosCol b3a_00b_pNegCol
      2585 2592 6015 6030 5000 0
      48 1 3 1 b3a_00b_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00b_od0_66 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
