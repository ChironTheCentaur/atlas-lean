/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400baaCore

/-!
# Mixed Odd Chunk 9 for `[0.517,0.5177]x[1.3225,1.32375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b4_00baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00baa_od9_0 :
    b4_00baa_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_1 :
    b4_00baa_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_2 :
    b4_00baa_odBoxOk 9
      ⟨162, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_3 :
    b4_00baa_odBoxOk 9
      ⟨163, 164, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_4 :
    b4_00baa_odBoxOk 9
      ⟨328, 329, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_5 :
    b4_00baa_odBoxOk 9
      ⟨329, 330, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_6 :
    b4_00baa_odBoxOk 9
      ⟨330, 331, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_7 :
    b4_00baa_odBoxOk 9
      ⟨331, 332, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_8 :
    b4_00baa_odBoxOk 9
      ⟨332, 333, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_9 :
    b4_00baa_odBoxOk 9
      ⟨333, 334, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_10 :
    b4_00baa_odBoxOk 9
      ⟨167, 168, 16, 38, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_11 :
    b4_00baa_odBoxOk 9
      ⟨168, 169, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_12 :
    b4_00baa_odBoxOk 9
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_13 :
    b4_00baa_odBoxOk 9
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_14 :
    b4_00baa_odBoxOk 9
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_15 :
    b4_00baa_odBoxOk 9
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_16 :
    b4_00baa_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_17 :
    b4_00baa_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_18 :
    b4_00baa_odBoxOk 9
      ⟨175, 177, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_19 :
    b4_00baa_odBoxOk 9
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_20 :
    b4_00baa_odBoxOk 9
      ⟨179, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_21 :
    b4_00baa_odBoxOk 9
      ⟨181, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_22 :
    b4_00baa_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_23 :
    b4_00baa_odBoxOk 9
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_24 :
    b4_00baa_odBoxOk 9
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_25 :
    b4_00baa_odBoxOk 9
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_26 :
    b4_00baa_odBoxOk 9
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_27 :
    b4_00baa_odBoxOk 9
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_28 :
    b4_00baa_odBoxOk 9
      ⟨195, 199, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_29 :
    b4_00baa_odBoxOk 9
      ⟨199, 203, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_30 :
    b4_00baa_odBoxOk 9
      ⟨203, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_31 :
    b4_00baa_odBoxOk 9
      ⟨207, 211, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_32 :
    b4_00baa_odBoxOk 9
      ⟨211, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_33 :
    b4_00baa_odBoxOk 9
      ⟨215, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_34 :
    b4_00baa_odBoxOk 9
      ⟨219, 223, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_35 :
    b4_00baa_odBoxOk 9
      ⟨223, 227, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_36 :
    b4_00baa_odBoxOk 9
      ⟨227, 231, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_37 :
    b4_00baa_odBoxOk 9
      ⟨231, 235, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_38 :
    b4_00baa_odBoxOk 9
      ⟨235, 239, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_39 :
    b4_00baa_odBoxOk 9
      ⟨239, 247, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_40 :
    b4_00baa_odBoxOk 9
      ⟨247, 255, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_41 :
    b4_00baa_odBoxOk 9
      ⟨255, 263, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_42 :
    b4_00baa_odBoxOk 9
      ⟨263, 271, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_43 :
    b4_00baa_odBoxOk 9
      ⟨271, 279, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_44 :
    b4_00baa_odBoxOk 9
      ⟨279, 287, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_45 :
    b4_00baa_odBoxOk 9
      ⟨287, 295, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_46 :
    b4_00baa_odBoxOk 9
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_47 :
    b4_00baa_odBoxOk 9
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_48 :
    b4_00baa_odBoxOk 9
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_49 :
    b4_00baa_odBoxOk 9
      ⟨319, 335, 16, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_50 :
    b4_00baa_odBoxOk 9
      ⟨335, 351, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_51 :
    b4_00baa_odBoxOk 9
      ⟨351, 367, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_52 :
    b4_00baa_odBoxOk 9
      ⟨367, 383, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_53 :
    b4_00baa_odBoxOk 9
      ⟨383, 399, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_54 :
    b4_00baa_odBoxOk 9
      ⟨399, 415, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_55 :
    b4_00baa_odBoxOk 9
      ⟨415, 431, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_56 :
    b4_00baa_odBoxOk 9
      ⟨431, 447, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_57 :
    b4_00baa_odBoxOk 9
      ⟨447, 463, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_58 :
    b4_00baa_odBoxOk 9
      ⟨463, 495, 16, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_59 :
    b4_00baa_odBoxOk 9
      ⟨495, 527, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_60 :
    b4_00baa_odBoxOk 9
      ⟨527, 559, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_61 :
    b4_00baa_odBoxOk 9
      ⟨559, 591, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_62 :
    b4_00baa_odBoxOk 9
      ⟨591, 623, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_63 :
    b4_00baa_odBoxOk 9
      ⟨623, 655, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_64 :
    b4_00baa_odBoxOk 9
      ⟨655, 687, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_65 :
    b4_00baa_odBoxOk 9
      ⟨687, 719, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00baa_od9_66 :
    b4_00baa_odBoxOk 9
      ⟨719, 768, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b4_00baa_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00baa_pPos b4_00baa_pNeg b4_00baa_pPosCol b4_00baa_pNegCol
      10340 10354 26450 26475 20000 9
      48 1 10 1 b4_00baa_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00baa_od9_66 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
