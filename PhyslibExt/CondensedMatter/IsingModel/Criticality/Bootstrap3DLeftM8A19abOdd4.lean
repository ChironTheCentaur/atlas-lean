/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A19abCore

/-!
# Mixed Odd Chunk 4 for `[0.516,0.517]x[1.21625,1.2175]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m8a_19ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_19ab_od4_0 :
    m8a_19ab_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_1 :
    m8a_19ab_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_2 :
    m8a_19ab_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_3 :
    m8a_19ab_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_4 :
    m8a_19ab_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_5 :
    m8a_19ab_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_6 :
    m8a_19ab_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_7 :
    m8a_19ab_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_8 :
    m8a_19ab_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_9 :
    m8a_19ab_odBoxOk 4
      ⟨177, 178, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_10 :
    m8a_19ab_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_11 :
    m8a_19ab_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_12 :
    m8a_19ab_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_13 :
    m8a_19ab_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_14 :
    m8a_19ab_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_15 :
    m8a_19ab_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_16 :
    m8a_19ab_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_17 :
    m8a_19ab_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_18 :
    m8a_19ab_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_19 :
    m8a_19ab_odBoxOk 4
      ⟨187, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_20 :
    m8a_19ab_odBoxOk 4
      ⟨189, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_21 :
    m8a_19ab_odBoxOk 4
      ⟨191, 193, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_22 :
    m8a_19ab_odBoxOk 4
      ⟨193, 195, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_23 :
    m8a_19ab_odBoxOk 4
      ⟨195, 197, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_24 :
    m8a_19ab_odBoxOk 4
      ⟨197, 199, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_25 :
    m8a_19ab_odBoxOk 4
      ⟨199, 201, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_26 :
    m8a_19ab_odBoxOk 4
      ⟨201, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_27 :
    m8a_19ab_odBoxOk 4
      ⟨203, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_28 :
    m8a_19ab_odBoxOk 4
      ⟨207, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_29 :
    m8a_19ab_odBoxOk 4
      ⟨211, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_30 :
    m8a_19ab_odBoxOk 4
      ⟨215, 219, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_31 :
    m8a_19ab_odBoxOk 4
      ⟨219, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_32 :
    m8a_19ab_odBoxOk 4
      ⟨223, 227, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_33 :
    m8a_19ab_odBoxOk 4
      ⟨227, 231, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_34 :
    m8a_19ab_odBoxOk 4
      ⟨231, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_35 :
    m8a_19ab_odBoxOk 4
      ⟨239, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_36 :
    m8a_19ab_odBoxOk 4
      ⟨247, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_37 :
    m8a_19ab_odBoxOk 4
      ⟨255, 263, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_38 :
    m8a_19ab_odBoxOk 4
      ⟨263, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_39 :
    m8a_19ab_odBoxOk 4
      ⟨271, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_40 :
    m8a_19ab_odBoxOk 4
      ⟨279, 287, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_41 :
    m8a_19ab_odBoxOk 4
      ⟨287, 295, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_42 :
    m8a_19ab_odBoxOk 4
      ⟨295, 303, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_43 :
    m8a_19ab_odBoxOk 4
      ⟨303, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_44 :
    m8a_19ab_odBoxOk 4
      ⟨319, 335, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_45 :
    m8a_19ab_odBoxOk 4
      ⟨335, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_46 :
    m8a_19ab_odBoxOk 4
      ⟨351, 367, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_47 :
    m8a_19ab_odBoxOk 4
      ⟨367, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_48 :
    m8a_19ab_odBoxOk 4
      ⟨383, 399, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_49 :
    m8a_19ab_odBoxOk 4
      ⟨399, 415, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_50 :
    m8a_19ab_odBoxOk 4
      ⟨415, 431, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_51 :
    m8a_19ab_odBoxOk 4
      ⟨431, 463, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_52 :
    m8a_19ab_odBoxOk 4
      ⟨463, 495, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_53 :
    m8a_19ab_odBoxOk 4
      ⟨495, 527, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_54 :
    m8a_19ab_odBoxOk 4
      ⟨527, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_55 :
    m8a_19ab_odBoxOk 4
      ⟨559, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_56 :
    m8a_19ab_odBoxOk 4
      ⟨591, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_57 :
    m8a_19ab_odBoxOk 4
      ⟨623, 655, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_58 :
    m8a_19ab_odBoxOk 4
      ⟨655, 719, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_59 :
    m8a_19ab_odBoxOk 4
      ⟨719, 783, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_60 :
    m8a_19ab_odBoxOk 4
      ⟨783, 847, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_61 :
    m8a_19ab_odBoxOk 4
      ⟨847, 911, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_62 :
    m8a_19ab_odBoxOk 4
      ⟨911, 975, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_63 :
    m8a_19ab_odBoxOk 4
      ⟨975, 1039, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_64 :
    m8a_19ab_odBoxOk 4
      ⟨1039, 1103, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_65 :
    m8a_19ab_odBoxOk 4
      ⟨1103, 1231, 32, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_66 :
    m8a_19ab_odBoxOk 4
      ⟨1231, 1359, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_67 :
    m8a_19ab_odBoxOk 4
      ⟨1359, 1487, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ab_od4_68 :
    m8a_19ab_odBoxOk 4
      ⟨1487, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8a_19ab_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_19ab_pPos m8a_19ab_pNeg m8a_19ab_pPosCol m8a_19ab_pNegCol
      2064 2068 4865 4870 4000 4
      48 1 5 1 m8a_19ab_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ab_od4_68 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
