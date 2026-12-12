/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1100Core

/-!
# Mixed Odd Chunk 9 for `[0.515,0.516]x[1.404,1.4045]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t11_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_00_od9_0 :
    m9t11_00_odBoxOk 9
      ⟨80, 81, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_1 :
    m9t11_00_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_2 :
    m9t11_00_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_3 :
    m9t11_00_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_4 :
    m9t11_00_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_5 :
    m9t11_00_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_6 :
    m9t11_00_odBoxOk 9
      ⟨167, 168, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_7 :
    m9t11_00_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_8 :
    m9t11_00_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_9 :
    m9t11_00_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_10 :
    m9t11_00_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_11 :
    m9t11_00_odBoxOk 9
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_12 :
    m9t11_00_odBoxOk 9
      ⟨341, 342, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_13 :
    m9t11_00_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_14 :
    m9t11_00_odBoxOk 9
      ⟨343, 344, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_15 :
    m9t11_00_odBoxOk 9
      ⟨344, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_16 :
    m9t11_00_odBoxOk 9
      ⟨345, 346, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_17 :
    m9t11_00_odBoxOk 9
      ⟨173, 174, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_18 :
    m9t11_00_odBoxOk 9
      ⟨174, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_19 :
    m9t11_00_odBoxOk 9
      ⟨175, 176, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_20 :
    m9t11_00_odBoxOk 9
      ⟨176, 177, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_21 :
    m9t11_00_odBoxOk 9
      ⟨177, 178, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_22 :
    m9t11_00_odBoxOk 9
      ⟨89, 90, 8, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_23 :
    m9t11_00_odBoxOk 9
      ⟨90, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_24 :
    m9t11_00_odBoxOk 9
      ⟨91, 92, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_25 :
    m9t11_00_odBoxOk 9
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_26 :
    m9t11_00_odBoxOk 9
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_27 :
    m9t11_00_odBoxOk 9
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_28 :
    m9t11_00_odBoxOk 9
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_29 :
    m9t11_00_odBoxOk 9
      ⟨48, 49, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_30 :
    m9t11_00_odBoxOk 9
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_31 :
    m9t11_00_odBoxOk 9
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_32 :
    m9t11_00_odBoxOk 9
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_33 :
    m9t11_00_odBoxOk 9
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_34 :
    m9t11_00_odBoxOk 9
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_35 :
    m9t11_00_odBoxOk 9
      ⟨54, 55, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_36 :
    m9t11_00_odBoxOk 9
      ⟨55, 57, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_37 :
    m9t11_00_odBoxOk 9
      ⟨57, 59, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_38 :
    m9t11_00_odBoxOk 9
      ⟨59, 61, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_39 :
    m9t11_00_odBoxOk 9
      ⟨61, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_40 :
    m9t11_00_odBoxOk 9
      ⟨63, 65, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_41 :
    m9t11_00_odBoxOk 9
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_42 :
    m9t11_00_odBoxOk 9
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_43 :
    m9t11_00_odBoxOk 9
      ⟨69, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_44 :
    m9t11_00_odBoxOk 9
      ⟨73, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_45 :
    m9t11_00_odBoxOk 9
      ⟨77, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_46 :
    m9t11_00_odBoxOk 9
      ⟨81, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_47 :
    m9t11_00_odBoxOk 9
      ⟨85, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_48 :
    m9t11_00_odBoxOk 9
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_49 :
    m9t11_00_odBoxOk 9
      ⟨93, 97, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_50 :
    m9t11_00_odBoxOk 9
      ⟨97, 105, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_51 :
    m9t11_00_odBoxOk 9
      ⟨105, 113, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_52 :
    m9t11_00_odBoxOk 9
      ⟨113, 121, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_53 :
    m9t11_00_odBoxOk 9
      ⟨121, 129, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_54 :
    m9t11_00_odBoxOk 9
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_55 :
    m9t11_00_odBoxOk 9
      ⟨137, 145, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_56 :
    m9t11_00_odBoxOk 9
      ⟨145, 153, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_57 :
    m9t11_00_odBoxOk 9
      ⟨153, 169, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_58 :
    m9t11_00_odBoxOk 9
      ⟨169, 185, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_00_od9_59 :
    m9t11_00_odBoxOk 9
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t11_00_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_00_pPos m9t11_00_pNeg m9t11_00_pPosCol m9t11_00_pNegCol
      1030 1032 2808 2809 2000 9
      48 1 10 1 m9t11_00_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_00_od9_59 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
