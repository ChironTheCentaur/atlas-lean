/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S00Core

/-!
# Mixed Even Chunk 6 for `[0.516,0.5165]x[1.3975,1.39775]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `m9t07s_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_00_ev12_0 :
    m9t07s_00_evBoxOk 12 ⟨416, 417, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_1 :
    m9t07s_00_evBoxOk 12 ⟨417, 419, 32, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_2 :
    m9t07s_00_evBoxOk 12 ⟨419, 421, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_3 :
    m9t07s_00_evBoxOk 12 ⟨421, 423, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_4 :
    m9t07s_00_evBoxOk 12 ⟨423, 425, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_5 :
    m9t07s_00_evBoxOk 12 ⟨425, 427, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_6 :
    m9t07s_00_evBoxOk 12 ⟨427, 431, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_7 :
    m9t07s_00_evBoxOk 12 ⟨431, 435, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_8 :
    m9t07s_00_evBoxOk 12 ⟨435, 439, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_9 :
    m9t07s_00_evBoxOk 12 ⟨439, 443, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_10 :
    m9t07s_00_evBoxOk 12 ⟨443, 447, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_11 :
    m9t07s_00_evBoxOk 12 ⟨447, 451, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_12 :
    m9t07s_00_evBoxOk 12 ⟨451, 455, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_13 :
    m9t07s_00_evBoxOk 12 ⟨455, 459, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_14 :
    m9t07s_00_evBoxOk 12 ⟨459, 463, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_15 :
    m9t07s_00_evBoxOk 12 ⟨463, 467, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_16 :
    m9t07s_00_evBoxOk 12 ⟨467, 471, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_17 :
    m9t07s_00_evBoxOk 12 ⟨471, 475, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_18 :
    m9t07s_00_evBoxOk 12 ⟨475, 479, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_19 :
    m9t07s_00_evBoxOk 12 ⟨479, 483, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_20 :
    m9t07s_00_evBoxOk 12 ⟨483, 487, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_21 :
    m9t07s_00_evBoxOk 12 ⟨487, 491, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_22 :
    m9t07s_00_evBoxOk 12 ⟨491, 495, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_23 :
    m9t07s_00_evBoxOk 12 ⟨495, 503, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_24 :
    m9t07s_00_evBoxOk 12 ⟨503, 511, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_25 :
    m9t07s_00_evBoxOk 12 ⟨511, 519, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_26 :
    m9t07s_00_evBoxOk 12 ⟨519, 527, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_27 :
    m9t07s_00_evBoxOk 12 ⟨527, 535, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_28 :
    m9t07s_00_evBoxOk 12 ⟨535, 543, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_29 :
    m9t07s_00_evBoxOk 12 ⟨543, 551, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_30 :
    m9t07s_00_evBoxOk 12 ⟨551, 559, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_31 :
    m9t07s_00_evBoxOk 12 ⟨559, 567, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_32 :
    m9t07s_00_evBoxOk 12 ⟨567, 575, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_33 :
    m9t07s_00_evBoxOk 12 ⟨575, 583, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_34 :
    m9t07s_00_evBoxOk 12 ⟨583, 591, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_35 :
    m9t07s_00_evBoxOk 12 ⟨591, 599, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_36 :
    m9t07s_00_evBoxOk 12 ⟨599, 607, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_37 :
    m9t07s_00_evBoxOk 12 ⟨607, 615, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_38 :
    m9t07s_00_evBoxOk 12 ⟨615, 623, 32, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_39 :
    m9t07s_00_evBoxOk 12 ⟨623, 631, 32, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_40 :
    m9t07s_00_evBoxOk 12 ⟨631, 639, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_41 :
    m9t07s_00_evBoxOk 12 ⟨639, 647, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_42 :
    m9t07s_00_evBoxOk 12 ⟨647, 655, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_43 :
    m9t07s_00_evBoxOk 12 ⟨655, 663, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_44 :
    m9t07s_00_evBoxOk 12 ⟨663, 671, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_45 :
    m9t07s_00_evBoxOk 12 ⟨671, 687, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_46 :
    m9t07s_00_evBoxOk 12 ⟨687, 703, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_47 :
    m9t07s_00_evBoxOk 12 ⟨703, 719, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_48 :
    m9t07s_00_evBoxOk 12 ⟨719, 735, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_49 :
    m9t07s_00_evBoxOk 12 ⟨735, 751, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_50 :
    m9t07s_00_evBoxOk 12 ⟨751, 767, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_51 :
    m9t07s_00_evBoxOk 12 ⟨767, 783, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_52 :
    m9t07s_00_evBoxOk 12 ⟨783, 799, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_53 :
    m9t07s_00_evBoxOk 12 ⟨799, 815, 32, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_54 :
    m9t07s_00_evBoxOk 12 ⟨815, 831, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_55 :
    m9t07s_00_evBoxOk 12 ⟨831, 847, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_56 :
    m9t07s_00_evBoxOk 12 ⟨847, 863, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_57 :
    m9t07s_00_evBoxOk 12 ⟨863, 879, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_58 :
    m9t07s_00_evBoxOk 12 ⟨879, 895, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_59 :
    m9t07s_00_evBoxOk 12 ⟨895, 911, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_60 :
    m9t07s_00_evBoxOk 12 ⟨911, 927, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_61 :
    m9t07s_00_evBoxOk 12 ⟨927, 943, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_62 :
    m9t07s_00_evBoxOk 12 ⟨943, 959, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_63 :
    m9t07s_00_evBoxOk 12 ⟨959, 975, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_64 :
    m9t07s_00_evBoxOk 12 ⟨975, 991, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_65 :
    m9t07s_00_evBoxOk 12 ⟨991, 1007, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_66 :
    m9t07s_00_evBoxOk 12 ⟨1007, 1023, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_67 :
    m9t07s_00_evBoxOk 12 ⟨1023, 1039, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_68 :
    m9t07s_00_evBoxOk 12 ⟨1039, 1055, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_69 :
    m9t07s_00_evBoxOk 12 ⟨1055, 1087, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_70 :
    m9t07s_00_evBoxOk 12 ⟨1087, 1119, 32, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_71 :
    m9t07s_00_evBoxOk 12 ⟨1119, 1151, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_72 :
    m9t07s_00_evBoxOk 12 ⟨1151, 1183, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_73 :
    m9t07s_00_evBoxOk 12 ⟨1183, 1215, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_74 :
    m9t07s_00_evBoxOk 12 ⟨1215, 1247, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_75 :
    m9t07s_00_evBoxOk 12 ⟨1247, 1279, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_76 :
    m9t07s_00_evBoxOk 12 ⟨1279, 1311, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_77 :
    m9t07s_00_evBoxOk 12 ⟨1311, 1343, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_78 :
    m9t07s_00_evBoxOk 12 ⟨1343, 1375, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_79 :
    m9t07s_00_evBoxOk 12 ⟨1375, 1407, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_80 :
    m9t07s_00_evBoxOk 12 ⟨1407, 1439, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_81 :
    m9t07s_00_evBoxOk 12 ⟨1439, 1471, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_82 :
    m9t07s_00_evBoxOk 12 ⟨1471, 1503, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_83 :
    m9t07s_00_evBoxOk 12 ⟨1503, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev12_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      12 48 1
      911 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      12 48 1
      13 1 (m9t07s_00_ev12_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_59 <|
  hr
private theorem m9t07s_00_ev12_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      12 48 1
      911 32 m9t07s_00_ev12_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev12_83 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t07s_00_ev12_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      12 48 1
      13 1 m9t07s_00_ev12_boxes = true :=
  m9t07s_00_ev12_ok_s0 <|
  m9t07s_00_ev12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
