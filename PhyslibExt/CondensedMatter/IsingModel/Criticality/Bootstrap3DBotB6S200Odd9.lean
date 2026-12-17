/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S200Core

/-!
# Mixed Odd Chunk 9 for `[0.517,0.5177]x[1.394,1.3945]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6s2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_00_od9_0 :
    b6s2_00_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_1 :
    b6s2_00_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_2 :
    b6s2_00_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_3 :
    b6s2_00_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_4 :
    b6s2_00_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_5 :
    b6s2_00_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_6 :
    b6s2_00_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_7 :
    b6s2_00_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_8 :
    b6s2_00_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_9 :
    b6s2_00_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_10 :
    b6s2_00_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_11 :
    b6s2_00_odBoxOk 9
      ⟨338, 339, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_12 :
    b6s2_00_odBoxOk 9
      ⟨339, 340, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_13 :
    b6s2_00_odBoxOk 9
      ⟨340, 341, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_14 :
    b6s2_00_odBoxOk 9
      ⟨341, 342, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_15 :
    b6s2_00_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_16 :
    b6s2_00_odBoxOk 9
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_17 :
    b6s2_00_odBoxOk 9
      ⟨172, 173, 16, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_18 :
    b6s2_00_odBoxOk 9
      ⟨173, 174, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_19 :
    b6s2_00_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_20 :
    b6s2_00_odBoxOk 9
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_21 :
    b6s2_00_odBoxOk 9
      ⟨88, 89, 8, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_22 :
    b6s2_00_odBoxOk 9
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_23 :
    b6s2_00_odBoxOk 9
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_24 :
    b6s2_00_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_25 :
    b6s2_00_odBoxOk 9
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_26 :
    b6s2_00_odBoxOk 9
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_27 :
    b6s2_00_odBoxOk 9
      ⟨47, 48, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_28 :
    b6s2_00_odBoxOk 9
      ⟨48, 49, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_29 :
    b6s2_00_odBoxOk 9
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_30 :
    b6s2_00_odBoxOk 9
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_31 :
    b6s2_00_odBoxOk 9
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_32 :
    b6s2_00_odBoxOk 9
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_33 :
    b6s2_00_odBoxOk 9
      ⟨53, 54, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_34 :
    b6s2_00_odBoxOk 9
      ⟨54, 55, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_35 :
    b6s2_00_odBoxOk 9
      ⟨55, 57, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_36 :
    b6s2_00_odBoxOk 9
      ⟨57, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_37 :
    b6s2_00_odBoxOk 9
      ⟨59, 61, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_38 :
    b6s2_00_odBoxOk 9
      ⟨61, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_39 :
    b6s2_00_odBoxOk 9
      ⟨63, 65, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_40 :
    b6s2_00_odBoxOk 9
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_41 :
    b6s2_00_odBoxOk 9
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_42 :
    b6s2_00_odBoxOk 9
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_43 :
    b6s2_00_odBoxOk 9
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_44 :
    b6s2_00_odBoxOk 9
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_45 :
    b6s2_00_odBoxOk 9
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_46 :
    b6s2_00_odBoxOk 9
      ⟨77, 79, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_47 :
    b6s2_00_odBoxOk 9
      ⟨79, 81, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_48 :
    b6s2_00_odBoxOk 9
      ⟨81, 83, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_49 :
    b6s2_00_odBoxOk 9
      ⟨83, 87, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_50 :
    b6s2_00_odBoxOk 9
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_51 :
    b6s2_00_odBoxOk 9
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_52 :
    b6s2_00_odBoxOk 9
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_53 :
    b6s2_00_odBoxOk 9
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_54 :
    b6s2_00_odBoxOk 9
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_55 :
    b6s2_00_odBoxOk 9
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_56 :
    b6s2_00_odBoxOk 9
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_57 :
    b6s2_00_odBoxOk 9
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_58 :
    b6s2_00_odBoxOk 9
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_59 :
    b6s2_00_odBoxOk 9
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_60 :
    b6s2_00_odBoxOk 9
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_61 :
    b6s2_00_odBoxOk 9
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_62 :
    b6s2_00_odBoxOk 9
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_63 :
    b6s2_00_odBoxOk 9
      ⟨139, 147, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_64 :
    b6s2_00_odBoxOk 9
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_65 :
    b6s2_00_odBoxOk 9
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_66 :
    b6s2_00_odBoxOk 9
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_67 :
    b6s2_00_odBoxOk 9
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_68 :
    b6s2_00_odBoxOk 9
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_00_od9_69 :
    b6s2_00_odBoxOk 9
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2_00_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_pPos b6s2_00_pNeg b6s2_00_pPosCol b6s2_00_pNegCol
      5170 5177 13940 13945 10000 9
      48 1 10 1 b6s2_00_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_00_od9_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
