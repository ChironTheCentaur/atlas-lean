/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S201Core

/-!
# Mixed Odd Chunk 9 for `[0.517,0.5177]x[1.3945,1.395]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6s2_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_01_od9_0 :
    b6s2_01_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_1 :
    b6s2_01_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_2 :
    b6s2_01_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_3 :
    b6s2_01_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_4 :
    b6s2_01_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_5 :
    b6s2_01_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_6 :
    b6s2_01_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_7 :
    b6s2_01_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_8 :
    b6s2_01_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_9 :
    b6s2_01_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_10 :
    b6s2_01_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_11 :
    b6s2_01_odBoxOk 9
      ⟨338, 339, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_12 :
    b6s2_01_odBoxOk 9
      ⟨339, 340, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_13 :
    b6s2_01_odBoxOk 9
      ⟨340, 341, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_14 :
    b6s2_01_odBoxOk 9
      ⟨341, 342, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_15 :
    b6s2_01_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_16 :
    b6s2_01_odBoxOk 9
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_17 :
    b6s2_01_odBoxOk 9
      ⟨172, 173, 16, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_18 :
    b6s2_01_odBoxOk 9
      ⟨173, 174, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_19 :
    b6s2_01_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_20 :
    b6s2_01_odBoxOk 9
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_21 :
    b6s2_01_odBoxOk 9
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_22 :
    b6s2_01_odBoxOk 9
      ⟨177, 179, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_23 :
    b6s2_01_odBoxOk 9
      ⟨179, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_24 :
    b6s2_01_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_25 :
    b6s2_01_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_26 :
    b6s2_01_odBoxOk 9
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_27 :
    b6s2_01_odBoxOk 9
      ⟨187, 191, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_28 :
    b6s2_01_odBoxOk 9
      ⟨191, 195, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_29 :
    b6s2_01_odBoxOk 9
      ⟨195, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_30 :
    b6s2_01_odBoxOk 9
      ⟨199, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_31 :
    b6s2_01_odBoxOk 9
      ⟨203, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_32 :
    b6s2_01_odBoxOk 9
      ⟨207, 211, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_33 :
    b6s2_01_odBoxOk 9
      ⟨211, 215, 16, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_34 :
    b6s2_01_odBoxOk 9
      ⟨215, 219, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_35 :
    b6s2_01_odBoxOk 9
      ⟨219, 223, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_36 :
    b6s2_01_odBoxOk 9
      ⟨223, 231, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_37 :
    b6s2_01_odBoxOk 9
      ⟨231, 239, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_38 :
    b6s2_01_odBoxOk 9
      ⟨239, 247, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_39 :
    b6s2_01_odBoxOk 9
      ⟨247, 255, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_40 :
    b6s2_01_odBoxOk 9
      ⟨255, 263, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_41 :
    b6s2_01_odBoxOk 9
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_42 :
    b6s2_01_odBoxOk 9
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_43 :
    b6s2_01_odBoxOk 9
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_44 :
    b6s2_01_odBoxOk 9
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_45 :
    b6s2_01_odBoxOk 9
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_46 :
    b6s2_01_odBoxOk 9
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_47 :
    b6s2_01_odBoxOk 9
      ⟨311, 319, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_48 :
    b6s2_01_odBoxOk 9
      ⟨319, 327, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_49 :
    b6s2_01_odBoxOk 9
      ⟨327, 343, 16, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_50 :
    b6s2_01_odBoxOk 9
      ⟨343, 359, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_51 :
    b6s2_01_odBoxOk 9
      ⟨359, 375, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_52 :
    b6s2_01_odBoxOk 9
      ⟨375, 391, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_53 :
    b6s2_01_odBoxOk 9
      ⟨391, 407, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_54 :
    b6s2_01_odBoxOk 9
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_55 :
    b6s2_01_odBoxOk 9
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_56 :
    b6s2_01_odBoxOk 9
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_57 :
    b6s2_01_odBoxOk 9
      ⟨455, 471, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_58 :
    b6s2_01_odBoxOk 9
      ⟨471, 487, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_59 :
    b6s2_01_odBoxOk 9
      ⟨487, 503, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_60 :
    b6s2_01_odBoxOk 9
      ⟨503, 519, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_61 :
    b6s2_01_odBoxOk 9
      ⟨519, 535, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_62 :
    b6s2_01_odBoxOk 9
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_63 :
    b6s2_01_odBoxOk 9
      ⟨551, 583, 16, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_64 :
    b6s2_01_odBoxOk 9
      ⟨583, 615, 16, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_65 :
    b6s2_01_odBoxOk 9
      ⟨615, 647, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_66 :
    b6s2_01_odBoxOk 9
      ⟨647, 679, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_67 :
    b6s2_01_odBoxOk 9
      ⟨679, 711, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_68 :
    b6s2_01_odBoxOk 9
      ⟨1422, 1479, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od9_69 :
    b6s2_01_odBoxOk 9
      ⟨1479, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2_01_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_pPos b6s2_01_pNeg b6s2_01_pPosCol b6s2_01_pNegCol
      5170 5177 13945 13950 10000 9
      48 1 10 1 b6s2_01_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od9_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
