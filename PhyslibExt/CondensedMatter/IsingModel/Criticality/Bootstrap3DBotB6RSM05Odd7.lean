/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM05Core

/-!
# Mixed Odd Chunk 7 for `[0.517625,0.51775]x[1.3997,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6rsm_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_05_od7_0 :
    b6rsm_05_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_1 :
    b6rsm_05_odBoxOk 7
      ⟨65, 66, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_2 :
    b6rsm_05_odBoxOk 7
      ⟨66, 67, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_3 :
    b6rsm_05_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_4 :
    b6rsm_05_odBoxOk 7
      ⟨135, 136, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_5 :
    b6rsm_05_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_6 :
    b6rsm_05_odBoxOk 7
      ⟨137, 138, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_7 :
    b6rsm_05_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_8 :
    b6rsm_05_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_9 :
    b6rsm_05_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_10 :
    b6rsm_05_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_11 :
    b6rsm_05_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_12 :
    b6rsm_05_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_13 :
    b6rsm_05_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_14 :
    b6rsm_05_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_15 :
    b6rsm_05_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_16 :
    b6rsm_05_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_17 :
    b6rsm_05_odBoxOk 7
      ⟨567, 568, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_18 :
    b6rsm_05_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_19 :
    b6rsm_05_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_20 :
    b6rsm_05_odBoxOk 7
      ⟨285, 286, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_21 :
    b6rsm_05_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_22 :
    b6rsm_05_odBoxOk 7
      ⟨287, 288, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_23 :
    b6rsm_05_odBoxOk 7
      ⟨144, 145, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_24 :
    b6rsm_05_odBoxOk 7
      ⟨145, 146, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_25 :
    b6rsm_05_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_26 :
    b6rsm_05_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_27 :
    b6rsm_05_odBoxOk 7
      ⟨74, 75, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_28 :
    b6rsm_05_odBoxOk 7
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_29 :
    b6rsm_05_odBoxOk 7
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_30 :
    b6rsm_05_odBoxOk 7
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_31 :
    b6rsm_05_odBoxOk 7
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_32 :
    b6rsm_05_odBoxOk 7
      ⟨79, 80, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_33 :
    b6rsm_05_odBoxOk 7
      ⟨40, 41, 4, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_34 :
    b6rsm_05_odBoxOk 7
      ⟨41, 42, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_35 :
    b6rsm_05_odBoxOk 7
      ⟨42, 43, 4, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_36 :
    b6rsm_05_odBoxOk 7
      ⟨43, 44, 4, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_37 :
    b6rsm_05_odBoxOk 7
      ⟨44, 45, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_38 :
    b6rsm_05_odBoxOk 7
      ⟨45, 46, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_39 :
    b6rsm_05_odBoxOk 7
      ⟨46, 47, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_40 :
    b6rsm_05_odBoxOk 7
      ⟨47, 48, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_41 :
    b6rsm_05_odBoxOk 7
      ⟨24, 25, 2, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_42 :
    b6rsm_05_odBoxOk 7
      ⟨25, 26, 2, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_43 :
    b6rsm_05_odBoxOk 7
      ⟨26, 27, 2, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_44 :
    b6rsm_05_odBoxOk 7
      ⟨27, 28, 2, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_45 :
    b6rsm_05_odBoxOk 7
      ⟨28, 29, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_46 :
    b6rsm_05_odBoxOk 7
      ⟨29, 30, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_47 :
    b6rsm_05_odBoxOk 7
      ⟨30, 31, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_48 :
    b6rsm_05_odBoxOk 7
      ⟨31, 32, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_49 :
    b6rsm_05_odBoxOk 7
      ⟨32, 33, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_50 :
    b6rsm_05_odBoxOk 7
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_51 :
    b6rsm_05_odBoxOk 7
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_52 :
    b6rsm_05_odBoxOk 7
      ⟨35, 36, 2, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_53 :
    b6rsm_05_odBoxOk 7
      ⟨18, 19, 1, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_54 :
    b6rsm_05_odBoxOk 7
      ⟨19, 20, 1, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_55 :
    b6rsm_05_odBoxOk 7
      ⟨20, 21, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_56 :
    b6rsm_05_odBoxOk 7
      ⟨21, 22, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_57 :
    b6rsm_05_odBoxOk 7
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_58 :
    b6rsm_05_odBoxOk 7
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_59 :
    b6rsm_05_odBoxOk 7
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_60 :
    b6rsm_05_odBoxOk 7
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_61 :
    b6rsm_05_odBoxOk 7
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_62 :
    b6rsm_05_odBoxOk 7
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_63 :
    b6rsm_05_odBoxOk 7
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_64 :
    b6rsm_05_odBoxOk 7
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_65 :
    b6rsm_05_odBoxOk 7
      ⟨30, 32, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_66 :
    b6rsm_05_odBoxOk 7
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_67 :
    b6rsm_05_odBoxOk 7
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_68 :
    b6rsm_05_odBoxOk 7
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_69 :
    b6rsm_05_odBoxOk 7
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_70 :
    b6rsm_05_odBoxOk 7
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_71 :
    b6rsm_05_odBoxOk 7
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_72 :
    b6rsm_05_odBoxOk 7
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_05_od7_73 :
    b6rsm_05_odBoxOk 7
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_05_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_05_pPos b6rsm_05_pNeg b6rsm_05_pPosCol b6rsm_05_pNegCol
      20705 20710 55988 55996 40000 7
      48 1 8 1 b6rsm_05_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_od7_73 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
