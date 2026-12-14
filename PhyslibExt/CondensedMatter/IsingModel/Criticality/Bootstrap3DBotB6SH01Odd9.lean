/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH01Core

/-!
# Mixed Odd Chunk 9 for `[0.517,0.51735]x[1.39725,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6sh_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_01_od9_0 :
    b6sh_01_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_1 :
    b6sh_01_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_2 :
    b6sh_01_odBoxOk 9
      ⟨81, 82, 8, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_3 :
    b6sh_01_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_4 :
    b6sh_01_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_5 :
    b6sh_01_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_6 :
    b6sh_01_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_7 :
    b6sh_01_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_8 :
    b6sh_01_odBoxOk 9
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_9 :
    b6sh_01_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_10 :
    b6sh_01_odBoxOk 9
      ⟨339, 340, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_11 :
    b6sh_01_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_12 :
    b6sh_01_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_13 :
    b6sh_01_odBoxOk 9
      ⟨682, 683, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_14 :
    b6sh_01_odBoxOk 9
      ⟨683, 684, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_15 :
    b6sh_01_odBoxOk 9
      ⟨684, 685, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_16 :
    b6sh_01_odBoxOk 9
      ⟨685, 686, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_17 :
    b6sh_01_odBoxOk 9
      ⟨343, 344, 32, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_18 :
    b6sh_01_odBoxOk 9
      ⟨344, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_19 :
    b6sh_01_odBoxOk 9
      ⟨345, 346, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_20 :
    b6sh_01_odBoxOk 9
      ⟨173, 174, 16, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_21 :
    b6sh_01_odBoxOk 9
      ⟨174, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_22 :
    b6sh_01_odBoxOk 9
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_23 :
    b6sh_01_odBoxOk 9
      ⟨176, 177, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_24 :
    b6sh_01_odBoxOk 9
      ⟨177, 179, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_25 :
    b6sh_01_odBoxOk 9
      ⟨179, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_26 :
    b6sh_01_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_27 :
    b6sh_01_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_28 :
    b6sh_01_odBoxOk 9
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_29 :
    b6sh_01_odBoxOk 9
      ⟨187, 191, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_30 :
    b6sh_01_odBoxOk 9
      ⟨191, 195, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_31 :
    b6sh_01_odBoxOk 9
      ⟨195, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_32 :
    b6sh_01_odBoxOk 9
      ⟨199, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_33 :
    b6sh_01_odBoxOk 9
      ⟨203, 207, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_34 :
    b6sh_01_odBoxOk 9
      ⟨207, 211, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_35 :
    b6sh_01_odBoxOk 9
      ⟨211, 215, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_36 :
    b6sh_01_odBoxOk 9
      ⟨215, 219, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_37 :
    b6sh_01_odBoxOk 9
      ⟨219, 223, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_38 :
    b6sh_01_odBoxOk 9
      ⟨223, 231, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_39 :
    b6sh_01_odBoxOk 9
      ⟨231, 239, 16, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_40 :
    b6sh_01_odBoxOk 9
      ⟨239, 247, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_41 :
    b6sh_01_odBoxOk 9
      ⟨247, 255, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_42 :
    b6sh_01_odBoxOk 9
      ⟨255, 263, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_43 :
    b6sh_01_odBoxOk 9
      ⟨263, 271, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_44 :
    b6sh_01_odBoxOk 9
      ⟨271, 279, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_45 :
    b6sh_01_odBoxOk 9
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_46 :
    b6sh_01_odBoxOk 9
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_47 :
    b6sh_01_odBoxOk 9
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_48 :
    b6sh_01_odBoxOk 9
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_49 :
    b6sh_01_odBoxOk 9
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_50 :
    b6sh_01_odBoxOk 9
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_51 :
    b6sh_01_odBoxOk 9
      ⟨327, 335, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_52 :
    b6sh_01_odBoxOk 9
      ⟨335, 351, 16, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_53 :
    b6sh_01_odBoxOk 9
      ⟨351, 367, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_54 :
    b6sh_01_odBoxOk 9
      ⟨367, 383, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_55 :
    b6sh_01_odBoxOk 9
      ⟨383, 399, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_56 :
    b6sh_01_odBoxOk 9
      ⟨399, 415, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_57 :
    b6sh_01_odBoxOk 9
      ⟨415, 431, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_58 :
    b6sh_01_odBoxOk 9
      ⟨431, 447, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_59 :
    b6sh_01_odBoxOk 9
      ⟨447, 463, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_60 :
    b6sh_01_odBoxOk 9
      ⟨463, 479, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_61 :
    b6sh_01_odBoxOk 9
      ⟨479, 495, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_62 :
    b6sh_01_odBoxOk 9
      ⟨495, 511, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_63 :
    b6sh_01_odBoxOk 9
      ⟨511, 527, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_64 :
    b6sh_01_odBoxOk 9
      ⟨527, 543, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_65 :
    b6sh_01_odBoxOk 9
      ⟨543, 559, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_66 :
    b6sh_01_odBoxOk 9
      ⟨559, 575, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_67 :
    b6sh_01_odBoxOk 9
      ⟨575, 607, 16, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_68 :
    b6sh_01_odBoxOk 9
      ⟨607, 639, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_69 :
    b6sh_01_odBoxOk 9
      ⟨639, 671, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_70 :
    b6sh_01_odBoxOk 9
      ⟨671, 703, 16, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_71 :
    b6sh_01_odBoxOk 9
      ⟨703, 735, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od9_72 :
    b6sh_01_odBoxOk 9
      ⟨735, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6sh_01_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_01_pPos b6sh_01_pNeg b6sh_01_pPosCol b6sh_01_pNegCol
      10340 10347 27945 27950 20000 9
      48 1 10 1 b6sh_01_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od9_72 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
