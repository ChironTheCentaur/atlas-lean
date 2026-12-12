/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A32bbbCore

/-!
# Mixed Odd Chunk 8 for `[0.51425,0.515]x[1.27375,1.275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m7a_32bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_32bbb_od8_0 :
    m7a_32bbb_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_1 :
    m7a_32bbb_odBoxOk 8
      ⟨73, 74, 8, 39, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_2 :
    m7a_32bbb_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_3 :
    m7a_32bbb_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_4 :
    m7a_32bbb_odBoxOk 8
      ⟨150, 151, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_5 :
    m7a_32bbb_odBoxOk 8
      ⟨151, 152, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_6 :
    m7a_32bbb_odBoxOk 8
      ⟨152, 153, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_7 :
    m7a_32bbb_odBoxOk 8
      ⟨153, 154, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_8 :
    m7a_32bbb_odBoxOk 8
      ⟨308, 309, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_9 :
    m7a_32bbb_odBoxOk 8
      ⟨309, 310, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_10 :
    m7a_32bbb_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_11 :
    m7a_32bbb_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_12 :
    m7a_32bbb_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_13 :
    m7a_32bbb_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_14 :
    m7a_32bbb_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_15 :
    m7a_32bbb_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_16 :
    m7a_32bbb_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_17 :
    m7a_32bbb_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_18 :
    m7a_32bbb_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_19 :
    m7a_32bbb_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_20 :
    m7a_32bbb_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_21 :
    m7a_32bbb_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_22 :
    m7a_32bbb_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_23 :
    m7a_32bbb_odBoxOk 8
      ⟨323, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_24 :
    m7a_32bbb_odBoxOk 8
      ⟨325, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_25 :
    m7a_32bbb_odBoxOk 8
      ⟨327, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_26 :
    m7a_32bbb_odBoxOk 8
      ⟨329, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_27 :
    m7a_32bbb_odBoxOk 8
      ⟨331, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_28 :
    m7a_32bbb_odBoxOk 8
      ⟨333, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_29 :
    m7a_32bbb_odBoxOk 8
      ⟨335, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_30 :
    m7a_32bbb_odBoxOk 8
      ⟨337, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_31 :
    m7a_32bbb_odBoxOk 8
      ⟨339, 343, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_32 :
    m7a_32bbb_odBoxOk 8
      ⟨343, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_33 :
    m7a_32bbb_odBoxOk 8
      ⟨347, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_34 :
    m7a_32bbb_odBoxOk 8
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_35 :
    m7a_32bbb_odBoxOk 8
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_36 :
    m7a_32bbb_odBoxOk 8
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_37 :
    m7a_32bbb_odBoxOk 8
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_38 :
    m7a_32bbb_odBoxOk 8
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_39 :
    m7a_32bbb_odBoxOk 8
      ⟨371, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_40 :
    m7a_32bbb_odBoxOk 8
      ⟨375, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_41 :
    m7a_32bbb_odBoxOk 8
      ⟨379, 387, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_42 :
    m7a_32bbb_odBoxOk 8
      ⟨387, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_43 :
    m7a_32bbb_odBoxOk 8
      ⟨395, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_44 :
    m7a_32bbb_odBoxOk 8
      ⟨403, 411, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_45 :
    m7a_32bbb_odBoxOk 8
      ⟨411, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_46 :
    m7a_32bbb_odBoxOk 8
      ⟨419, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_47 :
    m7a_32bbb_odBoxOk 8
      ⟨427, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_48 :
    m7a_32bbb_odBoxOk 8
      ⟨435, 443, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_49 :
    m7a_32bbb_odBoxOk 8
      ⟨443, 451, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_50 :
    m7a_32bbb_odBoxOk 8
      ⟨451, 459, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_51 :
    m7a_32bbb_odBoxOk 8
      ⟨459, 475, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_52 :
    m7a_32bbb_odBoxOk 8
      ⟨475, 491, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_53 :
    m7a_32bbb_odBoxOk 8
      ⟨491, 507, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_54 :
    m7a_32bbb_odBoxOk 8
      ⟨507, 523, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_55 :
    m7a_32bbb_odBoxOk 8
      ⟨523, 539, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_56 :
    m7a_32bbb_odBoxOk 8
      ⟨539, 555, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_57 :
    m7a_32bbb_odBoxOk 8
      ⟨555, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_58 :
    m7a_32bbb_odBoxOk 8
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_59 :
    m7a_32bbb_odBoxOk 8
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_60 :
    m7a_32bbb_odBoxOk 8
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_61 :
    m7a_32bbb_odBoxOk 8
      ⟨619, 651, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_62 :
    m7a_32bbb_odBoxOk 8
      ⟨651, 683, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_63 :
    m7a_32bbb_odBoxOk 8
      ⟨683, 715, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_64 :
    m7a_32bbb_odBoxOk 8
      ⟨715, 747, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_65 :
    m7a_32bbb_odBoxOk 8
      ⟨747, 779, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_66 :
    m7a_32bbb_odBoxOk 8
      ⟨779, 811, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_67 :
    m7a_32bbb_odBoxOk 8
      ⟨811, 843, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_68 :
    m7a_32bbb_odBoxOk 8
      ⟨843, 875, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_69 :
    m7a_32bbb_odBoxOk 8
      ⟨875, 907, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_70 :
    m7a_32bbb_odBoxOk 8
      ⟨907, 939, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_71 :
    m7a_32bbb_odBoxOk 8
      ⟨939, 1003, 32, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_72 :
    m7a_32bbb_odBoxOk 8
      ⟨1003, 1067, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_73 :
    m7a_32bbb_odBoxOk 8
      ⟨1067, 1131, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_74 :
    m7a_32bbb_odBoxOk 8
      ⟨1131, 1195, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_75 :
    m7a_32bbb_odBoxOk 8
      ⟨1195, 1259, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_76 :
    m7a_32bbb_odBoxOk 8
      ⟨1259, 1323, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_77 :
    m7a_32bbb_odBoxOk 8
      ⟨1323, 1387, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_78 :
    m7a_32bbb_odBoxOk 8
      ⟨1387, 1451, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_32bbb_od8_79 :
    m7a_32bbb_odBoxOk 8
      ⟨1451, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_32bbb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_32bbb_pPos m7a_32bbb_pNeg m7a_32bbb_pPosCol m7a_32bbb_pNegCol
      2057 2060 5095 5100 4000 8
      48 1 9 1 m7a_32bbb_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_32bbb_od8_79 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
