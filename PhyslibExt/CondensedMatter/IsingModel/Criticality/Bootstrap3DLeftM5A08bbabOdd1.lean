/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbabCore

/-!
# Mixed Odd Chunk 1 for `[0.509,0.50975]x[1.23875,1.24]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m5a_08bbab` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_08bbab_od2_0 :
    m5a_08bbab_odBoxOk 2
      ⟨24, 25, 8, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_1 :
    m5a_08bbab_odBoxOk 2
      ⟨50, 51, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_2 :
    m5a_08bbab_odBoxOk 2
      ⟨51, 52, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_3 :
    m5a_08bbab_odBoxOk 2
      ⟨52, 53, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_4 :
    m5a_08bbab_odBoxOk 2
      ⟨106, 107, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_5 :
    m5a_08bbab_odBoxOk 2
      ⟨107, 108, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_6 :
    m5a_08bbab_odBoxOk 2
      ⟨108, 109, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_7 :
    m5a_08bbab_odBoxOk 2
      ⟨109, 110, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_8 :
    m5a_08bbab_odBoxOk 2
      ⟨110, 111, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_9 :
    m5a_08bbab_odBoxOk 2
      ⟨111, 113, 32, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_10 :
    m5a_08bbab_odBoxOk 2
      ⟨113, 114, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_11 :
    m5a_08bbab_odBoxOk 2
      ⟨114, 115, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_12 :
    m5a_08bbab_odBoxOk 2
      ⟨115, 117, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_13 :
    m5a_08bbab_odBoxOk 2
      ⟨117, 119, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_14 :
    m5a_08bbab_odBoxOk 2
      ⟨119, 121, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_15 :
    m5a_08bbab_odBoxOk 2
      ⟨121, 123, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_16 :
    m5a_08bbab_odBoxOk 2
      ⟨123, 125, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_17 :
    m5a_08bbab_odBoxOk 2
      ⟨125, 127, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_18 :
    m5a_08bbab_odBoxOk 2
      ⟨127, 129, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_19 :
    m5a_08bbab_odBoxOk 2
      ⟨129, 131, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_20 :
    m5a_08bbab_odBoxOk 2
      ⟨131, 133, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_21 :
    m5a_08bbab_odBoxOk 2
      ⟨133, 135, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_22 :
    m5a_08bbab_odBoxOk 2
      ⟨135, 137, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_23 :
    m5a_08bbab_odBoxOk 2
      ⟨137, 139, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_24 :
    m5a_08bbab_odBoxOk 2
      ⟨139, 141, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_25 :
    m5a_08bbab_odBoxOk 2
      ⟨141, 143, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_26 :
    m5a_08bbab_odBoxOk 2
      ⟨143, 145, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_27 :
    m5a_08bbab_odBoxOk 2
      ⟨145, 147, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_28 :
    m5a_08bbab_odBoxOk 2
      ⟨147, 149, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_29 :
    m5a_08bbab_odBoxOk 2
      ⟨149, 151, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_30 :
    m5a_08bbab_odBoxOk 2
      ⟨151, 152, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_31 :
    m5a_08bbab_odBoxOk 2
      ⟨152, 153, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_32 :
    m5a_08bbab_odBoxOk 2
      ⟨153, 154, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_33 :
    m5a_08bbab_odBoxOk 2
      ⟨154, 155, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_34 :
    m5a_08bbab_odBoxOk 2
      ⟨155, 156, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_35 :
    m5a_08bbab_odBoxOk 2
      ⟨156, 157, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_36 :
    m5a_08bbab_odBoxOk 2
      ⟨157, 158, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_37 :
    m5a_08bbab_odBoxOk 2
      ⟨158, 159, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_38 :
    m5a_08bbab_odBoxOk 2
      ⟨159, 161, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_39 :
    m5a_08bbab_odBoxOk 2
      ⟨161, 163, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_40 :
    m5a_08bbab_odBoxOk 2
      ⟨163, 165, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_41 :
    m5a_08bbab_odBoxOk 2
      ⟨165, 167, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_42 :
    m5a_08bbab_odBoxOk 2
      ⟨167, 169, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_43 :
    m5a_08bbab_odBoxOk 2
      ⟨169, 173, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_44 :
    m5a_08bbab_odBoxOk 2
      ⟨173, 177, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_45 :
    m5a_08bbab_odBoxOk 2
      ⟨177, 181, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_46 :
    m5a_08bbab_odBoxOk 2
      ⟨181, 185, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_47 :
    m5a_08bbab_odBoxOk 2
      ⟨185, 189, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_48 :
    m5a_08bbab_odBoxOk 2
      ⟨189, 197, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_49 :
    m5a_08bbab_odBoxOk 2
      ⟨197, 205, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_50 :
    m5a_08bbab_odBoxOk 2
      ⟨205, 213, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_51 :
    m5a_08bbab_odBoxOk 2
      ⟨213, 221, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_52 :
    m5a_08bbab_odBoxOk 2
      ⟨221, 229, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_53 :
    m5a_08bbab_odBoxOk 2
      ⟨229, 237, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_54 :
    m5a_08bbab_odBoxOk 2
      ⟨237, 245, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_55 :
    m5a_08bbab_odBoxOk 2
      ⟨245, 261, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_56 :
    m5a_08bbab_odBoxOk 2
      ⟨261, 277, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_57 :
    m5a_08bbab_odBoxOk 2
      ⟨277, 293, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_58 :
    m5a_08bbab_odBoxOk 2
      ⟨293, 309, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_59 :
    m5a_08bbab_odBoxOk 2
      ⟨309, 325, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_60 :
    m5a_08bbab_odBoxOk 2
      ⟨325, 341, 32, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_61 :
    m5a_08bbab_odBoxOk 2
      ⟨341, 357, 32, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_62 :
    m5a_08bbab_odBoxOk 2
      ⟨357, 373, 32, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_63 :
    m5a_08bbab_odBoxOk 2
      ⟨373, 405, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_64 :
    m5a_08bbab_odBoxOk 2
      ⟨405, 437, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_65 :
    m5a_08bbab_odBoxOk 2
      ⟨437, 469, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_66 :
    m5a_08bbab_odBoxOk 2
      ⟨469, 501, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_67 :
    m5a_08bbab_odBoxOk 2
      ⟨501, 533, 32, 25, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_68 :
    m5a_08bbab_odBoxOk 2
      ⟨533, 565, 32, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_69 :
    m5a_08bbab_odBoxOk 2
      ⟨565, 597, 32, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_70 :
    m5a_08bbab_odBoxOk 2
      ⟨597, 629, 32, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_71 :
    m5a_08bbab_odBoxOk 2
      ⟨629, 693, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_72 :
    m5a_08bbab_odBoxOk 2
      ⟨693, 757, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_73 :
    m5a_08bbab_odBoxOk 2
      ⟨757, 821, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_74 :
    m5a_08bbab_odBoxOk 2
      ⟨821, 885, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_75 :
    m5a_08bbab_odBoxOk 2
      ⟨885, 949, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_76 :
    m5a_08bbab_odBoxOk 2
      ⟨949, 1013, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_77 :
    m5a_08bbab_odBoxOk 2
      ⟨1013, 1077, 32, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_78 :
    m5a_08bbab_odBoxOk 2
      ⟨1077, 1141, 32, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_79 :
    m5a_08bbab_odBoxOk 2
      ⟨1141, 1205, 32, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_80 :
    m5a_08bbab_odBoxOk 2
      ⟨1205, 1280, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbab_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbab_pPos m5a_08bbab_pNeg m5a_08bbab_pPosCol m5a_08bbab_pNegCol
      2036 2039 4955 4960 4000 2
      40 1
      325 32 rest = true) :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbab_pPos m5a_08bbab_pNeg m5a_08bbab_pPosCol m5a_08bbab_pNegCol
      2036 2039 4955 4960 4000 2
      40 1
      3 1 (m5a_08bbab_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_59 <|
  hr
private theorem m5a_08bbab_od2_ok_last :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbab_pPos m5a_08bbab_pNeg m5a_08bbab_pPosCol m5a_08bbab_pNegCol
      2036 2039 4955 4960 4000 2
      40 1
      325 32 m5a_08bbab_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbab_od2_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5a_08bbab_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbab_pPos m5a_08bbab_pNeg m5a_08bbab_pPosCol m5a_08bbab_pNegCol
      2036 2039 4955 4960 4000 2
      40 1
      3 1 m5a_08bbab_od2_boxes = true :=
  m5a_08bbab_od2_ok_s0 <|
  m5a_08bbab_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
