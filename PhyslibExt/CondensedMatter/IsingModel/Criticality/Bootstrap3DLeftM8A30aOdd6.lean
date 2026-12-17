/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A30aCore

/-!
# Mixed Odd Chunk 6 for `[0.516,0.517]x[1.27,1.2725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8a_30a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_30a_od6_0 :
    m8a_30a_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_1 :
    m8a_30a_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_2 :
    m8a_30a_odBoxOk 6
      ⟨114, 115, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_3 :
    m8a_30a_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_4 :
    m8a_30a_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_5 :
    m8a_30a_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_6 :
    m8a_30a_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_7 :
    m8a_30a_odBoxOk 6
      ⟨234, 235, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_8 :
    m8a_30a_odBoxOk 6
      ⟨235, 236, 32, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_9 :
    m8a_30a_odBoxOk 6
      ⟨472, 473, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_10 :
    m8a_30a_odBoxOk 6
      ⟨473, 474, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_11 :
    m8a_30a_odBoxOk 6
      ⟨474, 475, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_12 :
    m8a_30a_odBoxOk 6
      ⟨475, 476, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_13 :
    m8a_30a_odBoxOk 6
      ⟨238, 239, 32, 41, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_14 :
    m8a_30a_odBoxOk 6
      ⟨239, 240, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_15 :
    m8a_30a_odBoxOk 6
      ⟨240, 241, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_16 :
    m8a_30a_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_17 :
    m8a_30a_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_18 :
    m8a_30a_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_19 :
    m8a_30a_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_20 :
    m8a_30a_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_21 :
    m8a_30a_odBoxOk 6
      ⟨123, 124, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_22 :
    m8a_30a_odBoxOk 6
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_23 :
    m8a_30a_odBoxOk 6
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_24 :
    m8a_30a_odBoxOk 6
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_25 :
    m8a_30a_odBoxOk 6
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_26 :
    m8a_30a_odBoxOk 6
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_27 :
    m8a_30a_odBoxOk 6
      ⟨129, 131, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_28 :
    m8a_30a_odBoxOk 6
      ⟨131, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_29 :
    m8a_30a_odBoxOk 6
      ⟨133, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_30 :
    m8a_30a_odBoxOk 6
      ⟨135, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_31 :
    m8a_30a_odBoxOk 6
      ⟨137, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_32 :
    m8a_30a_odBoxOk 6
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_33 :
    m8a_30a_odBoxOk 6
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_34 :
    m8a_30a_odBoxOk 6
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_35 :
    m8a_30a_odBoxOk 6
      ⟨145, 149, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_36 :
    m8a_30a_odBoxOk 6
      ⟨149, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_37 :
    m8a_30a_odBoxOk 6
      ⟨153, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_38 :
    m8a_30a_odBoxOk 6
      ⟨157, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_39 :
    m8a_30a_odBoxOk 6
      ⟨161, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_40 :
    m8a_30a_odBoxOk 6
      ⟨165, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_41 :
    m8a_30a_odBoxOk 6
      ⟨169, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_42 :
    m8a_30a_odBoxOk 6
      ⟨173, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_43 :
    m8a_30a_odBoxOk 6
      ⟨177, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_44 :
    m8a_30a_odBoxOk 6
      ⟨185, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_45 :
    m8a_30a_odBoxOk 6
      ⟨193, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_46 :
    m8a_30a_odBoxOk 6
      ⟨201, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_47 :
    m8a_30a_odBoxOk 6
      ⟨209, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_48 :
    m8a_30a_odBoxOk 6
      ⟨217, 225, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_49 :
    m8a_30a_odBoxOk 6
      ⟨225, 233, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_50 :
    m8a_30a_odBoxOk 6
      ⟨233, 249, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_51 :
    m8a_30a_odBoxOk 6
      ⟨249, 265, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_52 :
    m8a_30a_odBoxOk 6
      ⟨265, 281, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_53 :
    m8a_30a_odBoxOk 6
      ⟨281, 297, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_54 :
    m8a_30a_odBoxOk 6
      ⟨297, 313, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_55 :
    m8a_30a_odBoxOk 6
      ⟨313, 329, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_56 :
    m8a_30a_odBoxOk 6
      ⟨329, 345, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_57 :
    m8a_30a_odBoxOk 6
      ⟨345, 377, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_58 :
    m8a_30a_odBoxOk 6
      ⟨377, 409, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_59 :
    m8a_30a_odBoxOk 6
      ⟨409, 441, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_60 :
    m8a_30a_odBoxOk 6
      ⟨441, 473, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_61 :
    m8a_30a_odBoxOk 6
      ⟨473, 505, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_62 :
    m8a_30a_odBoxOk 6
      ⟨505, 537, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_63 :
    m8a_30a_odBoxOk 6
      ⟨537, 569, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_64 :
    m8a_30a_odBoxOk 6
      ⟨569, 633, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_65 :
    m8a_30a_odBoxOk 6
      ⟨633, 697, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_66 :
    m8a_30a_odBoxOk 6
      ⟨697, 761, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_30a_od6_67 :
    m8a_30a_odBoxOk 6
      ⟨761, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8a_30a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30a_pPos m8a_30a_pNeg m8a_30a_pPosCol m8a_30a_pNegCol
      1032 1034 2540 2545 2000 6
      48 1 7 1 m8a_30a_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_30a_od6_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
