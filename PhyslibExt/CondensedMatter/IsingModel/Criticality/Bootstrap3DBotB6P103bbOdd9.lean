/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103bbCore

/-!
# Mixed Odd Chunk 9 for `[0.518225,0.5184]x[1.394,1.3945]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6p1_03bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1_03bb_od9_0 :
    b6p1_03bb_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_1 :
    b6p1_03bb_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_2 :
    b6p1_03bb_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_3 :
    b6p1_03bb_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_4 :
    b6p1_03bb_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_5 :
    b6p1_03bb_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_6 :
    b6p1_03bb_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_7 :
    b6p1_03bb_odBoxOk 9
      ⟨334, 335, 32, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_8 :
    b6p1_03bb_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_9 :
    b6p1_03bb_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_10 :
    b6p1_03bb_odBoxOk 9
      ⟨337, 338, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_11 :
    b6p1_03bb_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_12 :
    b6p1_03bb_odBoxOk 9
      ⟨677, 678, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_13 :
    b6p1_03bb_odBoxOk 9
      ⟨678, 679, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_14 :
    b6p1_03bb_odBoxOk 9
      ⟨679, 680, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_15 :
    b6p1_03bb_odBoxOk 9
      ⟨680, 681, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_16 :
    b6p1_03bb_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_17 :
    b6p1_03bb_odBoxOk 9
      ⟨341, 342, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_18 :
    b6p1_03bb_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_19 :
    b6p1_03bb_odBoxOk 9
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_20 :
    b6p1_03bb_odBoxOk 9
      ⟨172, 173, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_21 :
    b6p1_03bb_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_22 :
    b6p1_03bb_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_23 :
    b6p1_03bb_odBoxOk 9
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_24 :
    b6p1_03bb_odBoxOk 9
      ⟨88, 89, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_25 :
    b6p1_03bb_odBoxOk 9
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_26 :
    b6p1_03bb_odBoxOk 9
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_27 :
    b6p1_03bb_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_28 :
    b6p1_03bb_odBoxOk 9
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_29 :
    b6p1_03bb_odBoxOk 9
      ⟨93, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_30 :
    b6p1_03bb_odBoxOk 9
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_31 :
    b6p1_03bb_odBoxOk 9
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_32 :
    b6p1_03bb_odBoxOk 9
      ⟨99, 101, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_33 :
    b6p1_03bb_odBoxOk 9
      ⟨101, 103, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_34 :
    b6p1_03bb_odBoxOk 9
      ⟨103, 105, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_35 :
    b6p1_03bb_odBoxOk 9
      ⟨105, 107, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_36 :
    b6p1_03bb_odBoxOk 9
      ⟨107, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_37 :
    b6p1_03bb_odBoxOk 9
      ⟨111, 115, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_38 :
    b6p1_03bb_odBoxOk 9
      ⟨115, 119, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_39 :
    b6p1_03bb_odBoxOk 9
      ⟨119, 123, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_40 :
    b6p1_03bb_odBoxOk 9
      ⟨123, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_41 :
    b6p1_03bb_odBoxOk 9
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_42 :
    b6p1_03bb_odBoxOk 9
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_43 :
    b6p1_03bb_odBoxOk 9
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_44 :
    b6p1_03bb_odBoxOk 9
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_45 :
    b6p1_03bb_odBoxOk 9
      ⟨143, 147, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_46 :
    b6p1_03bb_odBoxOk 9
      ⟨147, 151, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_47 :
    b6p1_03bb_odBoxOk 9
      ⟨151, 159, 8, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_48 :
    b6p1_03bb_odBoxOk 9
      ⟨159, 167, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_49 :
    b6p1_03bb_odBoxOk 9
      ⟨167, 175, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_50 :
    b6p1_03bb_odBoxOk 9
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_51 :
    b6p1_03bb_odBoxOk 9
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_52 :
    b6p1_03bb_odBoxOk 9
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_53 :
    b6p1_03bb_odBoxOk 9
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_54 :
    b6p1_03bb_odBoxOk 9
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_55 :
    b6p1_03bb_odBoxOk 9
      ⟨215, 223, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_56 :
    b6p1_03bb_odBoxOk 9
      ⟨223, 231, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_57 :
    b6p1_03bb_odBoxOk 9
      ⟨231, 239, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_58 :
    b6p1_03bb_odBoxOk 9
      ⟨239, 255, 8, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_59 :
    b6p1_03bb_odBoxOk 9
      ⟨255, 271, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_60 :
    b6p1_03bb_odBoxOk 9
      ⟨271, 287, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_61 :
    b6p1_03bb_odBoxOk 9
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_62 :
    b6p1_03bb_odBoxOk 9
      ⟨303, 319, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_63 :
    b6p1_03bb_odBoxOk 9
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_64 :
    b6p1_03bb_odBoxOk 9
      ⟨335, 351, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_65 :
    b6p1_03bb_odBoxOk 9
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od9_66 :
    b6p1_03bb_odBoxOk 9
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6p1_03bb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_pPos b6p1_03bb_pNeg b6p1_03bb_pPosCol b6p1_03bb_pNegCol
      20729 20736 55760 55780 40000 9
      48 1 10 1 b6p1_03bb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od9_66 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
