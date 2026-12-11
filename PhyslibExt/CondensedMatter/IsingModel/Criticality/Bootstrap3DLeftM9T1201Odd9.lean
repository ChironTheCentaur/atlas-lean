/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1201Core

/-!
# Mixed Odd Chunk 9 for `[0.515,0.516]x[1.4065,1.407]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t12_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_01_od9_0 :
    m9t12_01_odBoxOk 9
      ⟨80, 81, 8, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_1 :
    m9t12_01_odBoxOk 9
      ⟨81, 82, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_2 :
    m9t12_01_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_3 :
    m9t12_01_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_4 :
    m9t12_01_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_5 :
    m9t12_01_odBoxOk 9
      ⟨167, 168, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_6 :
    m9t12_01_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_7 :
    m9t12_01_odBoxOk 9
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_8 :
    m9t12_01_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_9 :
    m9t12_01_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_10 :
    m9t12_01_odBoxOk 9
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_11 :
    m9t12_01_odBoxOk 9
      ⟨341, 342, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_12 :
    m9t12_01_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_13 :
    m9t12_01_odBoxOk 9
      ⟨343, 344, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_14 :
    m9t12_01_odBoxOk 9
      ⟨344, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_15 :
    m9t12_01_odBoxOk 9
      ⟨345, 346, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_16 :
    m9t12_01_odBoxOk 9
      ⟨173, 174, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_17 :
    m9t12_01_odBoxOk 9
      ⟨174, 175, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_18 :
    m9t12_01_odBoxOk 9
      ⟨175, 176, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_19 :
    m9t12_01_odBoxOk 9
      ⟨176, 177, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_20 :
    m9t12_01_odBoxOk 9
      ⟨177, 178, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_21 :
    m9t12_01_odBoxOk 9
      ⟨178, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_22 :
    m9t12_01_odBoxOk 9
      ⟨179, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_23 :
    m9t12_01_odBoxOk 9
      ⟨181, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_24 :
    m9t12_01_odBoxOk 9
      ⟨183, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_25 :
    m9t12_01_odBoxOk 9
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_26 :
    m9t12_01_odBoxOk 9
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_27 :
    m9t12_01_odBoxOk 9
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_28 :
    m9t12_01_odBoxOk 9
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_29 :
    m9t12_01_odBoxOk 9
      ⟨193, 197, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_30 :
    m9t12_01_odBoxOk 9
      ⟨197, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_31 :
    m9t12_01_odBoxOk 9
      ⟨201, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_32 :
    m9t12_01_odBoxOk 9
      ⟨205, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_33 :
    m9t12_01_odBoxOk 9
      ⟨209, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_34 :
    m9t12_01_odBoxOk 9
      ⟨213, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_35 :
    m9t12_01_odBoxOk 9
      ⟨217, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_36 :
    m9t12_01_odBoxOk 9
      ⟨221, 225, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_37 :
    m9t12_01_odBoxOk 9
      ⟨225, 233, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_38 :
    m9t12_01_odBoxOk 9
      ⟨233, 241, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_39 :
    m9t12_01_odBoxOk 9
      ⟨241, 249, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_40 :
    m9t12_01_odBoxOk 9
      ⟨249, 257, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_41 :
    m9t12_01_odBoxOk 9
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_42 :
    m9t12_01_odBoxOk 9
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_43 :
    m9t12_01_odBoxOk 9
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_44 :
    m9t12_01_odBoxOk 9
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_45 :
    m9t12_01_odBoxOk 9
      ⟨289, 305, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_46 :
    m9t12_01_odBoxOk 9
      ⟨305, 321, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_47 :
    m9t12_01_odBoxOk 9
      ⟨321, 337, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_48 :
    m9t12_01_odBoxOk 9
      ⟨337, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_49 :
    m9t12_01_odBoxOk 9
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_50 :
    m9t12_01_odBoxOk 9
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_51 :
    m9t12_01_odBoxOk 9
      ⟨385, 401, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_52 :
    m9t12_01_odBoxOk 9
      ⟨401, 417, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_53 :
    m9t12_01_odBoxOk 9
      ⟨417, 433, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_54 :
    m9t12_01_odBoxOk 9
      ⟨433, 465, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_55 :
    m9t12_01_odBoxOk 9
      ⟨465, 497, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_56 :
    m9t12_01_odBoxOk 9
      ⟨497, 529, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_57 :
    m9t12_01_odBoxOk 9
      ⟨529, 561, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_58 :
    m9t12_01_odBoxOk 9
      ⟨561, 593, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_59 :
    m9t12_01_odBoxOk 9
      ⟨593, 625, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_60 :
    m9t12_01_odBoxOk 9
      ⟨625, 657, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_61 :
    m9t12_01_odBoxOk 9
      ⟨657, 689, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_62 :
    m9t12_01_odBoxOk 9
      ⟨689, 721, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od9_63 :
    m9t12_01_odBoxOk 9
      ⟨721, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_01_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_01_pPos m9t12_01_pNeg m9t12_01_pPosCol m9t12_01_pNegCol
      1030 1032 2813 2814 2000 9
      48 1 10 1 m9t12_01_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od9_63 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
