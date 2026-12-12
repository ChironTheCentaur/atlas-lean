/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0207aCore

/-!
# Mixed Odd Chunk 8 for `[0.516,0.5165]x[1.3875,1.388]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t02_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_07a_od8_0 :
    m9t02_07a_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_1 :
    m9t02_07a_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_2 :
    m9t02_07a_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_3 :
    m9t02_07a_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_4 :
    m9t02_07a_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_5 :
    m9t02_07a_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_6 :
    m9t02_07a_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_7 :
    m9t02_07a_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_8 :
    m9t02_07a_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_9 :
    m9t02_07a_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_10 :
    m9t02_07a_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_11 :
    m9t02_07a_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_12 :
    m9t02_07a_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_13 :
    m9t02_07a_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_14 :
    m9t02_07a_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_15 :
    m9t02_07a_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_16 :
    m9t02_07a_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_17 :
    m9t02_07a_odBoxOk 8
      ⟨324, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_18 :
    m9t02_07a_odBoxOk 8
      ⟨325, 326, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_19 :
    m9t02_07a_odBoxOk 8
      ⟨326, 327, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_20 :
    m9t02_07a_odBoxOk 8
      ⟨327, 328, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_21 :
    m9t02_07a_odBoxOk 8
      ⟨328, 329, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_22 :
    m9t02_07a_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_23 :
    m9t02_07a_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_24 :
    m9t02_07a_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_25 :
    m9t02_07a_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_26 :
    m9t02_07a_odBoxOk 8
      ⟨333, 335, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_27 :
    m9t02_07a_odBoxOk 8
      ⟨335, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_28 :
    m9t02_07a_odBoxOk 8
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_29 :
    m9t02_07a_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_30 :
    m9t02_07a_odBoxOk 8
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_31 :
    m9t02_07a_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_32 :
    m9t02_07a_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_33 :
    m9t02_07a_odBoxOk 8
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_34 :
    m9t02_07a_odBoxOk 8
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_35 :
    m9t02_07a_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_36 :
    m9t02_07a_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_37 :
    m9t02_07a_odBoxOk 8
      ⟨355, 359, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_38 :
    m9t02_07a_odBoxOk 8
      ⟨359, 363, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_39 :
    m9t02_07a_odBoxOk 8
      ⟨363, 367, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_40 :
    m9t02_07a_odBoxOk 8
      ⟨367, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_41 :
    m9t02_07a_odBoxOk 8
      ⟨371, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_42 :
    m9t02_07a_odBoxOk 8
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_43 :
    m9t02_07a_odBoxOk 8
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_44 :
    m9t02_07a_odBoxOk 8
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_45 :
    m9t02_07a_odBoxOk 8
      ⟨387, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_46 :
    m9t02_07a_odBoxOk 8
      ⟨391, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_47 :
    m9t02_07a_odBoxOk 8
      ⟨395, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_48 :
    m9t02_07a_odBoxOk 8
      ⟨399, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_49 :
    m9t02_07a_odBoxOk 8
      ⟨403, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_50 :
    m9t02_07a_odBoxOk 8
      ⟨407, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_51 :
    m9t02_07a_odBoxOk 8
      ⟨411, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_52 :
    m9t02_07a_odBoxOk 8
      ⟨415, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_53 :
    m9t02_07a_odBoxOk 8
      ⟨419, 423, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_54 :
    m9t02_07a_odBoxOk 8
      ⟨423, 431, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_55 :
    m9t02_07a_odBoxOk 8
      ⟨431, 439, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_56 :
    m9t02_07a_odBoxOk 8
      ⟨439, 447, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_57 :
    m9t02_07a_odBoxOk 8
      ⟨447, 455, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_58 :
    m9t02_07a_odBoxOk 8
      ⟨455, 463, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_59 :
    m9t02_07a_odBoxOk 8
      ⟨463, 471, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_60 :
    m9t02_07a_odBoxOk 8
      ⟨471, 479, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_61 :
    m9t02_07a_odBoxOk 8
      ⟨479, 487, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_62 :
    m9t02_07a_odBoxOk 8
      ⟨487, 495, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_63 :
    m9t02_07a_odBoxOk 8
      ⟨495, 503, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_64 :
    m9t02_07a_odBoxOk 8
      ⟨503, 511, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_65 :
    m9t02_07a_odBoxOk 8
      ⟨511, 519, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_66 :
    m9t02_07a_odBoxOk 8
      ⟨519, 527, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_67 :
    m9t02_07a_odBoxOk 8
      ⟨527, 543, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_68 :
    m9t02_07a_odBoxOk 8
      ⟨543, 559, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_69 :
    m9t02_07a_odBoxOk 8
      ⟨559, 575, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_70 :
    m9t02_07a_odBoxOk 8
      ⟨575, 591, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_71 :
    m9t02_07a_odBoxOk 8
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_72 :
    m9t02_07a_odBoxOk 8
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_73 :
    m9t02_07a_odBoxOk 8
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_74 :
    m9t02_07a_odBoxOk 8
      ⟨639, 655, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_75 :
    m9t02_07a_odBoxOk 8
      ⟨655, 671, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_76 :
    m9t02_07a_odBoxOk 8
      ⟨671, 687, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_77 :
    m9t02_07a_odBoxOk 8
      ⟨687, 703, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_78 :
    m9t02_07a_odBoxOk 8
      ⟨703, 719, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_79 :
    m9t02_07a_odBoxOk 8
      ⟨719, 751, 32, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_80 :
    m9t02_07a_odBoxOk 8
      ⟨751, 783, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_81 :
    m9t02_07a_odBoxOk 8
      ⟨783, 815, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_82 :
    m9t02_07a_odBoxOk 8
      ⟨815, 847, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_83 :
    m9t02_07a_odBoxOk 8
      ⟨847, 879, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_84 :
    m9t02_07a_odBoxOk 8
      ⟨879, 911, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_85 :
    m9t02_07a_odBoxOk 8
      ⟨911, 943, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_86 :
    m9t02_07a_odBoxOk 8
      ⟨943, 975, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_87 :
    m9t02_07a_odBoxOk 8
      ⟨975, 1007, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_88 :
    m9t02_07a_odBoxOk 8
      ⟨1007, 1039, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_89 :
    m9t02_07a_odBoxOk 8
      ⟨1039, 1071, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_90 :
    m9t02_07a_odBoxOk 8
      ⟨1071, 1103, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_91 :
    m9t02_07a_odBoxOk 8
      ⟨1103, 1135, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_92 :
    m9t02_07a_odBoxOk 8
      ⟨1135, 1167, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_93 :
    m9t02_07a_odBoxOk 8
      ⟨1167, 1231, 32, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_94 :
    m9t02_07a_odBoxOk 8
      ⟨1231, 1295, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_95 :
    m9t02_07a_odBoxOk 8
      ⟨1295, 1359, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_96 :
    m9t02_07a_odBoxOk 8
      ⟨1359, 1423, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_97 :
    m9t02_07a_odBoxOk 8
      ⟨2846, 2959, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_98 :
    m9t02_07a_odBoxOk 8
      ⟨2959, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 8
      48 1
      471 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 8
      48 1
      9 1 (m9t02_07a_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_59 <|
  hr
private theorem m9t02_07a_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 8
      48 1
      471 32 m9t02_07a_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_07a_od8_98 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_07a_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 8
      48 1
      9 1 m9t02_07a_od8_boxes = true :=
  m9t02_07a_od8_ok_s0 <|
  m9t02_07a_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
