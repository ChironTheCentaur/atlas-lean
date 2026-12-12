/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B24aCore

/-!
# Mixed Odd Chunk 7 for `[0.5105,0.512]x[1.27,1.2725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m5b_24a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_24a_od7_0 :
    m5b_24a_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_1 :
    m5b_24a_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_2 :
    m5b_24a_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_3 :
    m5b_24a_odBoxOk 7
      ⟨132, 133, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_4 :
    m5b_24a_odBoxOk 7
      ⟨266, 267, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_5 :
    m5b_24a_odBoxOk 7
      ⟨267, 268, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_6 :
    m5b_24a_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_7 :
    m5b_24a_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_8 :
    m5b_24a_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_9 :
    m5b_24a_odBoxOk 7
      ⟨271, 272, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_10 :
    m5b_24a_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_11 :
    m5b_24a_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_12 :
    m5b_24a_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_13 :
    m5b_24a_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_14 :
    m5b_24a_odBoxOk 7
      ⟨138, 139, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_15 :
    m5b_24a_odBoxOk 7
      ⟨139, 140, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_16 :
    m5b_24a_odBoxOk 7
      ⟨140, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_17 :
    m5b_24a_odBoxOk 7
      ⟨141, 142, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_18 :
    m5b_24a_odBoxOk 7
      ⟨142, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_19 :
    m5b_24a_odBoxOk 7
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_20 :
    m5b_24a_odBoxOk 7
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_21 :
    m5b_24a_odBoxOk 7
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_22 :
    m5b_24a_odBoxOk 7
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_23 :
    m5b_24a_odBoxOk 7
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_24 :
    m5b_24a_odBoxOk 7
      ⟨74, 75, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_25 :
    m5b_24a_odBoxOk 7
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_26 :
    m5b_24a_odBoxOk 7
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_27 :
    m5b_24a_odBoxOk 7
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_28 :
    m5b_24a_odBoxOk 7
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_29 :
    m5b_24a_odBoxOk 7
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_30 :
    m5b_24a_odBoxOk 7
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_31 :
    m5b_24a_odBoxOk 7
      ⟨81, 82, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_32 :
    m5b_24a_odBoxOk 7
      ⟨82, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_33 :
    m5b_24a_odBoxOk 7
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_34 :
    m5b_24a_odBoxOk 7
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_35 :
    m5b_24a_odBoxOk 7
      ⟨85, 87, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_36 :
    m5b_24a_odBoxOk 7
      ⟨87, 89, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_37 :
    m5b_24a_odBoxOk 7
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_38 :
    m5b_24a_odBoxOk 7
      ⟨91, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_39 :
    m5b_24a_odBoxOk 7
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_40 :
    m5b_24a_odBoxOk 7
      ⟨95, 97, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_41 :
    m5b_24a_odBoxOk 7
      ⟨97, 99, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_42 :
    m5b_24a_odBoxOk 7
      ⟨99, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_43 :
    m5b_24a_odBoxOk 7
      ⟨101, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_44 :
    m5b_24a_odBoxOk 7
      ⟨103, 105, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_45 :
    m5b_24a_odBoxOk 7
      ⟨105, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_46 :
    m5b_24a_odBoxOk 7
      ⟨109, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_47 :
    m5b_24a_odBoxOk 7
      ⟨113, 117, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_48 :
    m5b_24a_odBoxOk 7
      ⟨117, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_49 :
    m5b_24a_odBoxOk 7
      ⟨121, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_50 :
    m5b_24a_odBoxOk 7
      ⟨125, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_51 :
    m5b_24a_odBoxOk 7
      ⟨129, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_52 :
    m5b_24a_odBoxOk 7
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_53 :
    m5b_24a_odBoxOk 7
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_54 :
    m5b_24a_odBoxOk 7
      ⟨141, 145, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_55 :
    m5b_24a_odBoxOk 7
      ⟨145, 153, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_56 :
    m5b_24a_odBoxOk 7
      ⟨153, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_57 :
    m5b_24a_odBoxOk 7
      ⟨161, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_58 :
    m5b_24a_odBoxOk 7
      ⟨169, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_59 :
    m5b_24a_odBoxOk 7
      ⟨177, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_60 :
    m5b_24a_odBoxOk 7
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_61 :
    m5b_24a_odBoxOk 7
      ⟨193, 201, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_62 :
    m5b_24a_odBoxOk 7
      ⟨201, 209, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_63 :
    m5b_24a_odBoxOk 7
      ⟨209, 217, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_64 :
    m5b_24a_odBoxOk 7
      ⟨217, 225, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_65 :
    m5b_24a_odBoxOk 7
      ⟨225, 233, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_66 :
    m5b_24a_odBoxOk 7
      ⟨233, 249, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_67 :
    m5b_24a_odBoxOk 7
      ⟨249, 265, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_68 :
    m5b_24a_odBoxOk 7
      ⟨265, 281, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_69 :
    m5b_24a_odBoxOk 7
      ⟨281, 297, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_70 :
    m5b_24a_odBoxOk 7
      ⟨297, 313, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_71 :
    m5b_24a_odBoxOk 7
      ⟨313, 329, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_72 :
    m5b_24a_odBoxOk 7
      ⟨329, 345, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_73 :
    m5b_24a_odBoxOk 7
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_24a_od7_74 :
    m5b_24a_odBoxOk 7
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_24a_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_24a_pPos m5b_24a_pNeg m5b_24a_pPosCol m5b_24a_pNegCol
      1021 1024 2540 2545 2000 7
      48 1 8 1 m5b_24a_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_24a_od7_74 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
