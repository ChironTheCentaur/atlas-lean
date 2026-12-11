/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1201Core

/-!
# Mixed Odd Chunk 8 for `[0.515,0.516]x[1.4065,1.407]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t12_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_01_od8_0 :
    m9t12_01_odBoxOk 8
      ⟨72, 73, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_1 :
    m9t12_01_odBoxOk 8
      ⟨73, 74, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_2 :
    m9t12_01_odBoxOk 8
      ⟨74, 75, 8, 39, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_3 :
    m9t12_01_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_4 :
    m9t12_01_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_5 :
    m9t12_01_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_6 :
    m9t12_01_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_7 :
    m9t12_01_odBoxOk 8
      ⟨154, 155, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_8 :
    m9t12_01_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_9 :
    m9t12_01_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_10 :
    m9t12_01_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_11 :
    m9t12_01_odBoxOk 8
      ⟨313, 314, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_12 :
    m9t12_01_odBoxOk 8
      ⟨314, 315, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_13 :
    m9t12_01_odBoxOk 8
      ⟨315, 316, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_14 :
    m9t12_01_odBoxOk 8
      ⟨316, 317, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_15 :
    m9t12_01_odBoxOk 8
      ⟨317, 318, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_16 :
    m9t12_01_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_17 :
    m9t12_01_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_18 :
    m9t12_01_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_19 :
    m9t12_01_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_20 :
    m9t12_01_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_21 :
    m9t12_01_odBoxOk 8
      ⟨323, 325, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_22 :
    m9t12_01_odBoxOk 8
      ⟨325, 327, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_23 :
    m9t12_01_odBoxOk 8
      ⟨327, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_24 :
    m9t12_01_odBoxOk 8
      ⟨329, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_25 :
    m9t12_01_odBoxOk 8
      ⟨331, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_26 :
    m9t12_01_odBoxOk 8
      ⟨333, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_27 :
    m9t12_01_odBoxOk 8
      ⟨335, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_28 :
    m9t12_01_odBoxOk 8
      ⟨339, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_29 :
    m9t12_01_odBoxOk 8
      ⟨343, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_30 :
    m9t12_01_odBoxOk 8
      ⟨347, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_31 :
    m9t12_01_odBoxOk 8
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_32 :
    m9t12_01_odBoxOk 8
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_33 :
    m9t12_01_odBoxOk 8
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_34 :
    m9t12_01_odBoxOk 8
      ⟨363, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_35 :
    m9t12_01_odBoxOk 8
      ⟨367, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_36 :
    m9t12_01_odBoxOk 8
      ⟨375, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_37 :
    m9t12_01_odBoxOk 8
      ⟨383, 391, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_38 :
    m9t12_01_odBoxOk 8
      ⟨391, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_39 :
    m9t12_01_odBoxOk 8
      ⟨399, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_40 :
    m9t12_01_odBoxOk 8
      ⟨407, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_41 :
    m9t12_01_odBoxOk 8
      ⟨415, 423, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_42 :
    m9t12_01_odBoxOk 8
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_43 :
    m9t12_01_odBoxOk 8
      ⟨431, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_44 :
    m9t12_01_odBoxOk 8
      ⟨439, 455, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_45 :
    m9t12_01_odBoxOk 8
      ⟨455, 471, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_46 :
    m9t12_01_odBoxOk 8
      ⟨471, 487, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_47 :
    m9t12_01_odBoxOk 8
      ⟨487, 503, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_48 :
    m9t12_01_odBoxOk 8
      ⟨503, 519, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_49 :
    m9t12_01_odBoxOk 8
      ⟨519, 535, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_50 :
    m9t12_01_odBoxOk 8
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_51 :
    m9t12_01_odBoxOk 8
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_52 :
    m9t12_01_odBoxOk 8
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_53 :
    m9t12_01_odBoxOk 8
      ⟨583, 615, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_54 :
    m9t12_01_odBoxOk 8
      ⟨615, 647, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_55 :
    m9t12_01_odBoxOk 8
      ⟨647, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_56 :
    m9t12_01_odBoxOk 8
      ⟨679, 711, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_57 :
    m9t12_01_odBoxOk 8
      ⟨711, 743, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_58 :
    m9t12_01_odBoxOk 8
      ⟨743, 775, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_59 :
    m9t12_01_odBoxOk 8
      ⟨775, 807, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_60 :
    m9t12_01_odBoxOk 8
      ⟨807, 839, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_61 :
    m9t12_01_odBoxOk 8
      ⟨839, 903, 32, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_62 :
    m9t12_01_odBoxOk 8
      ⟨903, 967, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_63 :
    m9t12_01_odBoxOk 8
      ⟨967, 1031, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_64 :
    m9t12_01_odBoxOk 8
      ⟨1031, 1095, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_65 :
    m9t12_01_odBoxOk 8
      ⟨1095, 1159, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_66 :
    m9t12_01_odBoxOk 8
      ⟨1159, 1223, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_67 :
    m9t12_01_odBoxOk 8
      ⟨1223, 1287, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_68 :
    m9t12_01_odBoxOk 8
      ⟨1287, 1351, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_69 :
    m9t12_01_odBoxOk 8
      ⟨1351, 1479, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_01_od8_70 :
    m9t12_01_odBoxOk 8
      ⟨1479, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_01_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_01_pPos m9t12_01_pNeg m9t12_01_pPosCol m9t12_01_pNegCol
      1030 1032 2813 2814 2000 8
      48 1 9 1 m9t12_01_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_01_od8_70 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
