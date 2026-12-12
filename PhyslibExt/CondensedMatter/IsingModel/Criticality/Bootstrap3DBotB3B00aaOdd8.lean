/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B00aaCore

/-!
# Mixed Odd Chunk 8 for `[0.517,0.5184]x[1.26,1.2615]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b3b_00aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_00aa_od8_0 :
    b3b_00aa_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_1 :
    b3b_00aa_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_2 :
    b3b_00aa_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_3 :
    b3b_00aa_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_4 :
    b3b_00aa_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_5 :
    b3b_00aa_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_6 :
    b3b_00aa_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_7 :
    b3b_00aa_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_8 :
    b3b_00aa_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_9 :
    b3b_00aa_odBoxOk 8
      ⟨156, 157, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_10 :
    b3b_00aa_odBoxOk 8
      ⟨157, 158, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_11 :
    b3b_00aa_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_12 :
    b3b_00aa_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_13 :
    b3b_00aa_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_14 :
    b3b_00aa_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_15 :
    b3b_00aa_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_16 :
    b3b_00aa_odBoxOk 8
      ⟨321, 323, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_17 :
    b3b_00aa_odBoxOk 8
      ⟨323, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_18 :
    b3b_00aa_odBoxOk 8
      ⟨325, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_19 :
    b3b_00aa_odBoxOk 8
      ⟨327, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_20 :
    b3b_00aa_odBoxOk 8
      ⟨329, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_21 :
    b3b_00aa_odBoxOk 8
      ⟨331, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_22 :
    b3b_00aa_odBoxOk 8
      ⟨333, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_23 :
    b3b_00aa_odBoxOk 8
      ⟨335, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_24 :
    b3b_00aa_odBoxOk 8
      ⟨337, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_25 :
    b3b_00aa_odBoxOk 8
      ⟨339, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_26 :
    b3b_00aa_odBoxOk 8
      ⟨343, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_27 :
    b3b_00aa_odBoxOk 8
      ⟨347, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_28 :
    b3b_00aa_odBoxOk 8
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_29 :
    b3b_00aa_odBoxOk 8
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_30 :
    b3b_00aa_odBoxOk 8
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_31 :
    b3b_00aa_odBoxOk 8
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_32 :
    b3b_00aa_odBoxOk 8
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_33 :
    b3b_00aa_odBoxOk 8
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_34 :
    b3b_00aa_odBoxOk 8
      ⟨375, 383, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_35 :
    b3b_00aa_odBoxOk 8
      ⟨383, 391, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_36 :
    b3b_00aa_odBoxOk 8
      ⟨391, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_37 :
    b3b_00aa_odBoxOk 8
      ⟨399, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_38 :
    b3b_00aa_odBoxOk 8
      ⟨407, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_39 :
    b3b_00aa_odBoxOk 8
      ⟨415, 423, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_40 :
    b3b_00aa_odBoxOk 8
      ⟨423, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_41 :
    b3b_00aa_odBoxOk 8
      ⟨431, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_42 :
    b3b_00aa_odBoxOk 8
      ⟨439, 447, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_43 :
    b3b_00aa_odBoxOk 8
      ⟨447, 455, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_44 :
    b3b_00aa_odBoxOk 8
      ⟨455, 471, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_45 :
    b3b_00aa_odBoxOk 8
      ⟨471, 487, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_46 :
    b3b_00aa_odBoxOk 8
      ⟨487, 503, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_47 :
    b3b_00aa_odBoxOk 8
      ⟨503, 519, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_48 :
    b3b_00aa_odBoxOk 8
      ⟨519, 535, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_49 :
    b3b_00aa_odBoxOk 8
      ⟨535, 551, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_50 :
    b3b_00aa_odBoxOk 8
      ⟨551, 567, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_51 :
    b3b_00aa_odBoxOk 8
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_52 :
    b3b_00aa_odBoxOk 8
      ⟨583, 615, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_53 :
    b3b_00aa_odBoxOk 8
      ⟨615, 647, 32, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_54 :
    b3b_00aa_odBoxOk 8
      ⟨647, 679, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_55 :
    b3b_00aa_odBoxOk 8
      ⟨679, 711, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_56 :
    b3b_00aa_odBoxOk 8
      ⟨711, 743, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_57 :
    b3b_00aa_odBoxOk 8
      ⟨743, 775, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_58 :
    b3b_00aa_odBoxOk 8
      ⟨775, 807, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_59 :
    b3b_00aa_odBoxOk 8
      ⟨807, 871, 32, 23, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_60 :
    b3b_00aa_odBoxOk 8
      ⟨871, 935, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_61 :
    b3b_00aa_odBoxOk 8
      ⟨935, 999, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_62 :
    b3b_00aa_odBoxOk 8
      ⟨999, 1063, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_63 :
    b3b_00aa_odBoxOk 8
      ⟨1063, 1127, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_64 :
    b3b_00aa_odBoxOk 8
      ⟨1127, 1191, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_65 :
    b3b_00aa_odBoxOk 8
      ⟨1191, 1255, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_66 :
    b3b_00aa_odBoxOk 8
      ⟨1255, 1319, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_67 :
    b3b_00aa_odBoxOk 8
      ⟨1319, 1447, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od8_68 :
    b3b_00aa_odBoxOk 8
      ⟨1447, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3b_00aa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 8
      48 1 9 1 b3b_00aa_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od8_68 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
