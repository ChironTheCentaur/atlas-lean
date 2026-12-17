/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B21bCore

/-!
# Mixed Odd Chunk 7 for `[0.5105,0.512]x[1.2575,1.26]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m5b_21b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_21b_od7_0 :
    m5b_21b_odBoxOk 7
      ⟨64, 65, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_1 :
    m5b_21b_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_2 :
    m5b_21b_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_3 :
    m5b_21b_odBoxOk 7
      ⟨132, 133, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_4 :
    m5b_21b_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_5 :
    m5b_21b_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_6 :
    m5b_21b_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_7 :
    m5b_21b_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_8 :
    m5b_21b_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_9 :
    m5b_21b_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_10 :
    m5b_21b_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_11 :
    m5b_21b_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_12 :
    m5b_21b_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_13 :
    m5b_21b_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_14 :
    m5b_21b_odBoxOk 7
      ⟨138, 139, 16, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_15 :
    m5b_21b_odBoxOk 7
      ⟨139, 140, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_16 :
    m5b_21b_odBoxOk 7
      ⟨140, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_17 :
    m5b_21b_odBoxOk 7
      ⟨141, 142, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_18 :
    m5b_21b_odBoxOk 7
      ⟨142, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_19 :
    m5b_21b_odBoxOk 7
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_20 :
    m5b_21b_odBoxOk 7
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_21 :
    m5b_21b_odBoxOk 7
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_22 :
    m5b_21b_odBoxOk 7
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_23 :
    m5b_21b_odBoxOk 7
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_24 :
    m5b_21b_odBoxOk 7
      ⟨74, 75, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_25 :
    m5b_21b_odBoxOk 7
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_26 :
    m5b_21b_odBoxOk 7
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_27 :
    m5b_21b_odBoxOk 7
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_28 :
    m5b_21b_odBoxOk 7
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_29 :
    m5b_21b_odBoxOk 7
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_30 :
    m5b_21b_odBoxOk 7
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_31 :
    m5b_21b_odBoxOk 7
      ⟨81, 82, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_32 :
    m5b_21b_odBoxOk 7
      ⟨82, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_33 :
    m5b_21b_odBoxOk 7
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_34 :
    m5b_21b_odBoxOk 7
      ⟨42, 43, 4, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_35 :
    m5b_21b_odBoxOk 7
      ⟨43, 44, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_36 :
    m5b_21b_odBoxOk 7
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_37 :
    m5b_21b_odBoxOk 7
      ⟨45, 46, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_38 :
    m5b_21b_odBoxOk 7
      ⟨46, 47, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_39 :
    m5b_21b_odBoxOk 7
      ⟨47, 48, 4, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_40 :
    m5b_21b_odBoxOk 7
      ⟨48, 49, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_41 :
    m5b_21b_odBoxOk 7
      ⟨49, 50, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_42 :
    m5b_21b_odBoxOk 7
      ⟨50, 51, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_43 :
    m5b_21b_odBoxOk 7
      ⟨51, 52, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_44 :
    m5b_21b_odBoxOk 7
      ⟨26, 27, 2, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_45 :
    m5b_21b_odBoxOk 7
      ⟨27, 28, 2, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_46 :
    m5b_21b_odBoxOk 7
      ⟨28, 29, 2, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_47 :
    m5b_21b_odBoxOk 7
      ⟨29, 30, 2, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_48 :
    m5b_21b_odBoxOk 7
      ⟨30, 31, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_49 :
    m5b_21b_odBoxOk 7
      ⟨31, 32, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_50 :
    m5b_21b_odBoxOk 7
      ⟨32, 33, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_51 :
    m5b_21b_odBoxOk 7
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_52 :
    m5b_21b_odBoxOk 7
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_53 :
    m5b_21b_odBoxOk 7
      ⟨35, 36, 2, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_54 :
    m5b_21b_odBoxOk 7
      ⟨18, 19, 1, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_55 :
    m5b_21b_odBoxOk 7
      ⟨19, 20, 1, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_56 :
    m5b_21b_odBoxOk 7
      ⟨20, 21, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_57 :
    m5b_21b_odBoxOk 7
      ⟨21, 22, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_58 :
    m5b_21b_odBoxOk 7
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_59 :
    m5b_21b_odBoxOk 7
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_60 :
    m5b_21b_odBoxOk 7
      ⟨24, 25, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_61 :
    m5b_21b_odBoxOk 7
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_62 :
    m5b_21b_odBoxOk 7
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_63 :
    m5b_21b_odBoxOk 7
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_64 :
    m5b_21b_odBoxOk 7
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_65 :
    m5b_21b_odBoxOk 7
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_66 :
    m5b_21b_odBoxOk 7
      ⟨31, 33, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_67 :
    m5b_21b_odBoxOk 7
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_68 :
    m5b_21b_odBoxOk 7
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_69 :
    m5b_21b_odBoxOk 7
      ⟨37, 39, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_70 :
    m5b_21b_odBoxOk 7
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_71 :
    m5b_21b_odBoxOk 7
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_72 :
    m5b_21b_odBoxOk 7
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_21b_od7_73 :
    m5b_21b_odBoxOk 7
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_21b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_21b_pPos m5b_21b_pNeg m5b_21b_pPosCol m5b_21b_pNegCol
      1021 1024 2515 2520 2000 7
      48 1 8 1 m5b_21b_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_21b_od7_73 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
