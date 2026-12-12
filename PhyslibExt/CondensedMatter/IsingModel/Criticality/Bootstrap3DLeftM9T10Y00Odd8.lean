/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T10Y00Core

/-!
# Mixed Odd Chunk 8 for `[0.51675,0.517]x[1.40225,1.4025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t10y_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10y_00_od8_0 :
    m9t10y_00_odBoxOk 8
      ⟨72, 73, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_1 :
    m9t10y_00_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_2 :
    m9t10y_00_odBoxOk 8
      ⟨148, 149, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_3 :
    m9t10y_00_odBoxOk 8
      ⟨149, 150, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_4 :
    m9t10y_00_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_5 :
    m9t10y_00_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_6 :
    m9t10y_00_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_7 :
    m9t10y_00_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_8 :
    m9t10y_00_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_9 :
    m9t10y_00_odBoxOk 8
      ⟨155, 156, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_10 :
    m9t10y_00_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_11 :
    m9t10y_00_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_12 :
    m9t10y_00_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_13 :
    m9t10y_00_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_14 :
    m9t10y_00_odBoxOk 8
      ⟨316, 317, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_15 :
    m9t10y_00_odBoxOk 8
      ⟨634, 635, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_16 :
    m9t10y_00_odBoxOk 8
      ⟨635, 636, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_17 :
    m9t10y_00_odBoxOk 8
      ⟨636, 637, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_18 :
    m9t10y_00_odBoxOk 8
      ⟨637, 638, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_19 :
    m9t10y_00_odBoxOk 8
      ⟨638, 639, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_20 :
    m9t10y_00_odBoxOk 8
      ⟨639, 640, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_21 :
    m9t10y_00_odBoxOk 8
      ⟨640, 641, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_22 :
    m9t10y_00_odBoxOk 8
      ⟨641, 642, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_23 :
    m9t10y_00_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_24 :
    m9t10y_00_odBoxOk 8
      ⟨643, 644, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_25 :
    m9t10y_00_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_26 :
    m9t10y_00_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_27 :
    m9t10y_00_odBoxOk 8
      ⟨324, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_28 :
    m9t10y_00_odBoxOk 8
      ⟨325, 326, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_29 :
    m9t10y_00_odBoxOk 8
      ⟨326, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_30 :
    m9t10y_00_odBoxOk 8
      ⟨327, 328, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_31 :
    m9t10y_00_odBoxOk 8
      ⟨164, 165, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_32 :
    m9t10y_00_odBoxOk 8
      ⟨165, 166, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_33 :
    m9t10y_00_odBoxOk 8
      ⟨166, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_34 :
    m9t10y_00_odBoxOk 8
      ⟨167, 168, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_35 :
    m9t10y_00_odBoxOk 8
      ⟨168, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_36 :
    m9t10y_00_odBoxOk 8
      ⟨169, 170, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_37 :
    m9t10y_00_odBoxOk 8
      ⟨170, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_38 :
    m9t10y_00_odBoxOk 8
      ⟨171, 172, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_39 :
    m9t10y_00_odBoxOk 8
      ⟨86, 87, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_40 :
    m9t10y_00_odBoxOk 8
      ⟨87, 88, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_41 :
    m9t10y_00_odBoxOk 8
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_42 :
    m9t10y_00_odBoxOk 8
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_43 :
    m9t10y_00_odBoxOk 8
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_44 :
    m9t10y_00_odBoxOk 8
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_45 :
    m9t10y_00_odBoxOk 8
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_46 :
    m9t10y_00_odBoxOk 8
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_47 :
    m9t10y_00_odBoxOk 8
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_48 :
    m9t10y_00_odBoxOk 8
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_49 :
    m9t10y_00_odBoxOk 8
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_50 :
    m9t10y_00_odBoxOk 8
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_51 :
    m9t10y_00_odBoxOk 8
      ⟨49, 50, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_52 :
    m9t10y_00_odBoxOk 8
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_53 :
    m9t10y_00_odBoxOk 8
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_54 :
    m9t10y_00_odBoxOk 8
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_55 :
    m9t10y_00_odBoxOk 8
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_56 :
    m9t10y_00_odBoxOk 8
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_57 :
    m9t10y_00_odBoxOk 8
      ⟨55, 56, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_58 :
    m9t10y_00_odBoxOk 8
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_59 :
    m9t10y_00_odBoxOk 8
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_60 :
    m9t10y_00_odBoxOk 8
      ⟨58, 59, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_61 :
    m9t10y_00_odBoxOk 8
      ⟨59, 60, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_62 :
    m9t10y_00_odBoxOk 8
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_63 :
    m9t10y_00_odBoxOk 8
      ⟨61, 62, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_64 :
    m9t10y_00_odBoxOk 8
      ⟨31, 32, 2, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_65 :
    m9t10y_00_odBoxOk 8
      ⟨32, 33, 2, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_66 :
    m9t10y_00_odBoxOk 8
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_67 :
    m9t10y_00_odBoxOk 8
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_68 :
    m9t10y_00_odBoxOk 8
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_69 :
    m9t10y_00_odBoxOk 8
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_70 :
    m9t10y_00_odBoxOk 8
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_71 :
    m9t10y_00_odBoxOk 8
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_72 :
    m9t10y_00_odBoxOk 8
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_73 :
    m9t10y_00_odBoxOk 8
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_74 :
    m9t10y_00_odBoxOk 8
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_75 :
    m9t10y_00_odBoxOk 8
      ⟨42, 43, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_76 :
    m9t10y_00_odBoxOk 8
      ⟨43, 44, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_77 :
    m9t10y_00_odBoxOk 8
      ⟨22, 23, 1, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_78 :
    m9t10y_00_odBoxOk 8
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_79 :
    m9t10y_00_odBoxOk 8
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_80 :
    m9t10y_00_odBoxOk 8
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_81 :
    m9t10y_00_odBoxOk 8
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_82 :
    m9t10y_00_odBoxOk 8
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_83 :
    m9t10y_00_odBoxOk 8
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_84 :
    m9t10y_00_odBoxOk 8
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_85 :
    m9t10y_00_odBoxOk 8
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_86 :
    m9t10y_00_odBoxOk 8
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_87 :
    m9t10y_00_odBoxOk 8
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_88 :
    m9t10y_00_odBoxOk 8
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_89 :
    m9t10y_00_odBoxOk 8
      ⟨34, 36, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_90 :
    m9t10y_00_odBoxOk 8
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_91 :
    m9t10y_00_odBoxOk 8
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_92 :
    m9t10y_00_odBoxOk 8
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_93 :
    m9t10y_00_odBoxOk 8
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_94 :
    m9t10y_00_odBoxOk 8
      ⟨44, 46, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_95 :
    m9t10y_00_odBoxOk 8
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10y_00_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_pPos m9t10y_00_pNeg m9t10y_00_pPosCol m9t10y_00_pNegCol
      2067 2068 5609 5610 4000 8
      48 1
      58 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_pPos m9t10y_00_pNeg m9t10y_00_pPosCol m9t10y_00_pNegCol
      2067 2068 5609 5610 4000 8
      48 1
      9 1 (m9t10y_00_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_59 <|
  hr
private theorem m9t10y_00_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_pPos m9t10y_00_pNeg m9t10y_00_pPosCol m9t10y_00_pNegCol
      2067 2068 5609 5610 4000 8
      48 1
      58 4 m9t10y_00_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_od8_95 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10y_00_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_pPos m9t10y_00_pNeg m9t10y_00_pPosCol m9t10y_00_pNegCol
      2067 2068 5609 5610 4000 8
      48 1
      9 1 m9t10y_00_od8_boxes = true :=
  m9t10y_00_od8_ok_s0 <|
  m9t10y_00_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
