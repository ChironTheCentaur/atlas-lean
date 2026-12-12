/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1004aCore

/-!
# Mixed Odd Chunk 1 for `[0.516,0.5165]x[1.402,1.4025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t10_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_04a_od1_0 :
    m9t10_04a_odBoxOk 1
      ⟨16, 17, 8, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_1 :
    m9t10_04a_odBoxOk 1
      ⟨17, 18, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_2 :
    m9t10_04a_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_3 :
    m9t10_04a_odBoxOk 1
      ⟨19, 20, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_4 :
    m9t10_04a_odBoxOk 1
      ⟨40, 41, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_5 :
    m9t10_04a_odBoxOk 1
      ⟨41, 42, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_6 :
    m9t10_04a_odBoxOk 1
      ⟨42, 43, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_7 :
    m9t10_04a_odBoxOk 1
      ⟨43, 44, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_8 :
    m9t10_04a_odBoxOk 1
      ⟨44, 45, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_9 :
    m9t10_04a_odBoxOk 1
      ⟨45, 46, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_10 :
    m9t10_04a_odBoxOk 1
      ⟨46, 47, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_11 :
    m9t10_04a_odBoxOk 1
      ⟨47, 48, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_12 :
    m9t10_04a_odBoxOk 1
      ⟨96, 97, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_13 :
    m9t10_04a_odBoxOk 1
      ⟨97, 98, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_14 :
    m9t10_04a_odBoxOk 1
      ⟨98, 99, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_15 :
    m9t10_04a_odBoxOk 1
      ⟨99, 100, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_16 :
    m9t10_04a_odBoxOk 1
      ⟨100, 101, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_17 :
    m9t10_04a_odBoxOk 1
      ⟨101, 102, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_18 :
    m9t10_04a_odBoxOk 1
      ⟨102, 103, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_19 :
    m9t10_04a_odBoxOk 1
      ⟨103, 104, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_20 :
    m9t10_04a_odBoxOk 1
      ⟨104, 105, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_21 :
    m9t10_04a_odBoxOk 1
      ⟨105, 106, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_22 :
    m9t10_04a_odBoxOk 1
      ⟨212, 213, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_23 :
    m9t10_04a_odBoxOk 1
      ⟨213, 214, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_24 :
    m9t10_04a_odBoxOk 1
      ⟨214, 215, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_25 :
    m9t10_04a_odBoxOk 1
      ⟨215, 216, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_26 :
    m9t10_04a_odBoxOk 1
      ⟨216, 217, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_27 :
    m9t10_04a_odBoxOk 1
      ⟨217, 218, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_28 :
    m9t10_04a_odBoxOk 1
      ⟨218, 219, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_29 :
    m9t10_04a_odBoxOk 1
      ⟨219, 220, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_30 :
    m9t10_04a_odBoxOk 1
      ⟨220, 221, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_31 :
    m9t10_04a_odBoxOk 1
      ⟨221, 222, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_32 :
    m9t10_04a_odBoxOk 1
      ⟨111, 112, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_33 :
    m9t10_04a_odBoxOk 1
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_34 :
    m9t10_04a_odBoxOk 1
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_35 :
    m9t10_04a_odBoxOk 1
      ⟨114, 115, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_36 :
    m9t10_04a_odBoxOk 1
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_37 :
    m9t10_04a_odBoxOk 1
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_38 :
    m9t10_04a_odBoxOk 1
      ⟨117, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_39 :
    m9t10_04a_odBoxOk 1
      ⟨119, 121, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_40 :
    m9t10_04a_odBoxOk 1
      ⟨121, 123, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_41 :
    m9t10_04a_odBoxOk 1
      ⟨123, 125, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_42 :
    m9t10_04a_odBoxOk 1
      ⟨125, 127, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_43 :
    m9t10_04a_odBoxOk 1
      ⟨127, 129, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_44 :
    m9t10_04a_odBoxOk 1
      ⟨129, 131, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_45 :
    m9t10_04a_odBoxOk 1
      ⟨131, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_46 :
    m9t10_04a_odBoxOk 1
      ⟨135, 139, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_47 :
    m9t10_04a_odBoxOk 1
      ⟨139, 143, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_48 :
    m9t10_04a_odBoxOk 1
      ⟨143, 147, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_49 :
    m9t10_04a_odBoxOk 1
      ⟨147, 151, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_50 :
    m9t10_04a_odBoxOk 1
      ⟨151, 155, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_51 :
    m9t10_04a_odBoxOk 1
      ⟨155, 159, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_52 :
    m9t10_04a_odBoxOk 1
      ⟨159, 163, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_53 :
    m9t10_04a_odBoxOk 1
      ⟨163, 167, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_54 :
    m9t10_04a_odBoxOk 1
      ⟨167, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_55 :
    m9t10_04a_odBoxOk 1
      ⟨175, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_56 :
    m9t10_04a_odBoxOk 1
      ⟨183, 191, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_57 :
    m9t10_04a_odBoxOk 1
      ⟨191, 199, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_58 :
    m9t10_04a_odBoxOk 1
      ⟨199, 207, 32, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_59 :
    m9t10_04a_odBoxOk 1
      ⟨207, 215, 32, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_60 :
    m9t10_04a_odBoxOk 1
      ⟨215, 223, 32, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_61 :
    m9t10_04a_odBoxOk 1
      ⟨223, 231, 32, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_62 :
    m9t10_04a_odBoxOk 1
      ⟨231, 239, 32, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_63 :
    m9t10_04a_odBoxOk 1
      ⟨239, 247, 32, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_64 :
    m9t10_04a_odBoxOk 1
      ⟨247, 255, 32, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_65 :
    m9t10_04a_odBoxOk 1
      ⟨255, 263, 32, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_66 :
    m9t10_04a_odBoxOk 1
      ⟨263, 271, 32, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_67 :
    m9t10_04a_odBoxOk 1
      ⟨271, 279, 32, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_68 :
    m9t10_04a_odBoxOk 1
      ⟨279, 287, 32, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_69 :
    m9t10_04a_odBoxOk 1
      ⟨287, 295, 32, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_70 :
    m9t10_04a_odBoxOk 1
      ⟨295, 303, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_71 :
    m9t10_04a_odBoxOk 1
      ⟨303, 311, 32, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_72 :
    m9t10_04a_odBoxOk 1
      ⟨311, 327, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_73 :
    m9t10_04a_odBoxOk 1
      ⟨327, 343, 32, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_74 :
    m9t10_04a_odBoxOk 1
      ⟨343, 359, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_75 :
    m9t10_04a_odBoxOk 1
      ⟨359, 375, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_76 :
    m9t10_04a_odBoxOk 1
      ⟨375, 391, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_77 :
    m9t10_04a_odBoxOk 1
      ⟨391, 407, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_78 :
    m9t10_04a_odBoxOk 1
      ⟨407, 423, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_79 :
    m9t10_04a_odBoxOk 1
      ⟨423, 439, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_80 :
    m9t10_04a_odBoxOk 1
      ⟨439, 455, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_81 :
    m9t10_04a_odBoxOk 1
      ⟨455, 471, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_82 :
    m9t10_04a_odBoxOk 1
      ⟨471, 487, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_83 :
    m9t10_04a_odBoxOk 1
      ⟨487, 503, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_84 :
    m9t10_04a_odBoxOk 1
      ⟨503, 535, 32, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_85 :
    m9t10_04a_odBoxOk 1
      ⟨535, 567, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_86 :
    m9t10_04a_odBoxOk 1
      ⟨567, 599, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_87 :
    m9t10_04a_odBoxOk 1
      ⟨599, 631, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_88 :
    m9t10_04a_odBoxOk 1
      ⟨631, 663, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_89 :
    m9t10_04a_odBoxOk 1
      ⟨663, 695, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_90 :
    m9t10_04a_odBoxOk 1
      ⟨695, 727, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_91 :
    m9t10_04a_odBoxOk 1
      ⟨727, 759, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_92 :
    m9t10_04a_odBoxOk 1
      ⟨759, 791, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_93 :
    m9t10_04a_odBoxOk 1
      ⟨791, 855, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_94 :
    m9t10_04a_odBoxOk 1
      ⟨855, 919, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_95 :
    m9t10_04a_odBoxOk 1
      ⟨919, 983, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_96 :
    m9t10_04a_odBoxOk 1
      ⟨983, 1047, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_97 :
    m9t10_04a_odBoxOk 1
      ⟨1047, 1111, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_98 :
    m9t10_04a_odBoxOk 1
      ⟨1111, 1175, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_99 :
    m9t10_04a_odBoxOk 1
      ⟨1175, 1239, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_100 :
    m9t10_04a_odBoxOk 1
      ⟨1239, 1303, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_101 :
    m9t10_04a_odBoxOk 1
      ⟨1303, 1431, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_102 :
    m9t10_04a_odBoxOk 1
      ⟨1431, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04a_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04a_pPos m9t10_04a_pNeg m9t10_04a_pPosCol m9t10_04a_pNegCol
      1032 1033 2804 2805 2000 1
      48 1
      215 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04a_pPos m9t10_04a_pNeg m9t10_04a_pPosCol m9t10_04a_pNegCol
      1032 1033 2804 2805 2000 1
      48 1
      2 1 (m9t10_04a_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_59 <|
  hr
private theorem m9t10_04a_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04a_pPos m9t10_04a_pNeg m9t10_04a_pPosCol m9t10_04a_pNegCol
      1032 1033 2804 2805 2000 1
      48 1
      215 32 m9t10_04a_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04a_od1_102 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_04a_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04a_pPos m9t10_04a_pNeg m9t10_04a_pPosCol m9t10_04a_pNegCol
      1032 1033 2804 2805 2000 1
      48 1
      2 1 m9t10_04a_od1_boxes = true :=
  m9t10_04a_od1_ok_s0 <|
  m9t10_04a_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
