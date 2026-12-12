/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A04aCore

/-!
# Mixed Odd Chunk 7 for `[0.517,0.5184]x[1.224,1.227]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b3a_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_04a_od7_0 :
    b3a_04a_odBoxOk 7
      ⟨64, 65, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_1 :
    b3a_04a_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_2 :
    b3a_04a_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_3 :
    b3a_04a_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_4 :
    b3a_04a_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_5 :
    b3a_04a_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_6 :
    b3a_04a_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_7 :
    b3a_04a_odBoxOk 7
      ⟨136, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_8 :
    b3a_04a_odBoxOk 7
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_9 :
    b3a_04a_odBoxOk 7
      ⟨138, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_10 :
    b3a_04a_odBoxOk 7
      ⟨139, 140, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_11 :
    b3a_04a_odBoxOk 7
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_12 :
    b3a_04a_odBoxOk 7
      ⟨141, 143, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_13 :
    b3a_04a_odBoxOk 7
      ⟨143, 145, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_14 :
    b3a_04a_odBoxOk 7
      ⟨145, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_15 :
    b3a_04a_odBoxOk 7
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_16 :
    b3a_04a_odBoxOk 7
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_17 :
    b3a_04a_odBoxOk 7
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_18 :
    b3a_04a_odBoxOk 7
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_19 :
    b3a_04a_odBoxOk 7
      ⟨155, 157, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_20 :
    b3a_04a_odBoxOk 7
      ⟨157, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_21 :
    b3a_04a_odBoxOk 7
      ⟨159, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_22 :
    b3a_04a_odBoxOk 7
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_23 :
    b3a_04a_odBoxOk 7
      ⟨163, 167, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_24 :
    b3a_04a_odBoxOk 7
      ⟨167, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_25 :
    b3a_04a_odBoxOk 7
      ⟨171, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_26 :
    b3a_04a_odBoxOk 7
      ⟨175, 179, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_27 :
    b3a_04a_odBoxOk 7
      ⟨179, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_28 :
    b3a_04a_odBoxOk 7
      ⟨183, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_29 :
    b3a_04a_odBoxOk 7
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_30 :
    b3a_04a_odBoxOk 7
      ⟨191, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_31 :
    b3a_04a_odBoxOk 7
      ⟨195, 199, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_32 :
    b3a_04a_odBoxOk 7
      ⟨199, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_33 :
    b3a_04a_odBoxOk 7
      ⟨203, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_34 :
    b3a_04a_odBoxOk 7
      ⟨207, 211, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_35 :
    b3a_04a_odBoxOk 7
      ⟨211, 215, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_36 :
    b3a_04a_odBoxOk 7
      ⟨215, 223, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_37 :
    b3a_04a_odBoxOk 7
      ⟨223, 231, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_38 :
    b3a_04a_odBoxOk 7
      ⟨231, 239, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_39 :
    b3a_04a_odBoxOk 7
      ⟨239, 247, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_40 :
    b3a_04a_odBoxOk 7
      ⟨247, 255, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_41 :
    b3a_04a_odBoxOk 7
      ⟨255, 263, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_42 :
    b3a_04a_odBoxOk 7
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_43 :
    b3a_04a_odBoxOk 7
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_44 :
    b3a_04a_odBoxOk 7
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_45 :
    b3a_04a_odBoxOk 7
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_46 :
    b3a_04a_odBoxOk 7
      ⟨295, 303, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_47 :
    b3a_04a_odBoxOk 7
      ⟨303, 319, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_48 :
    b3a_04a_odBoxOk 7
      ⟨319, 335, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_49 :
    b3a_04a_odBoxOk 7
      ⟨335, 351, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_50 :
    b3a_04a_odBoxOk 7
      ⟨351, 367, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_51 :
    b3a_04a_odBoxOk 7
      ⟨367, 383, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_52 :
    b3a_04a_odBoxOk 7
      ⟨383, 399, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_53 :
    b3a_04a_odBoxOk 7
      ⟨399, 415, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_54 :
    b3a_04a_odBoxOk 7
      ⟨415, 431, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_55 :
    b3a_04a_odBoxOk 7
      ⟨431, 447, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_56 :
    b3a_04a_odBoxOk 7
      ⟨447, 463, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_57 :
    b3a_04a_odBoxOk 7
      ⟨463, 479, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_58 :
    b3a_04a_odBoxOk 7
      ⟨479, 511, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_59 :
    b3a_04a_odBoxOk 7
      ⟨511, 543, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_60 :
    b3a_04a_odBoxOk 7
      ⟨543, 575, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_61 :
    b3a_04a_odBoxOk 7
      ⟨575, 607, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_62 :
    b3a_04a_odBoxOk 7
      ⟨607, 639, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_63 :
    b3a_04a_odBoxOk 7
      ⟨639, 671, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_64 :
    b3a_04a_odBoxOk 7
      ⟨671, 703, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_65 :
    b3a_04a_odBoxOk 7
      ⟨703, 735, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od7_66 :
    b3a_04a_odBoxOk 7
      ⟨735, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3a_04a_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04a_pPos b3a_04a_pNeg b3a_04a_pPosCol b3a_04a_pNegCol
      2585 2592 6120 6135 5000 7
      48 1 8 1 b3a_04a_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od7_66 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
