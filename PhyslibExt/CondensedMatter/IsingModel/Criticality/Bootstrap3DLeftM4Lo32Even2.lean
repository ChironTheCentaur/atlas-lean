/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo32Core

/-!
# Mixed Even Chunk 2 for `[0.508,0.509]x[1.18,1.1875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m4lo_32` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_32_ev4_0 :
    m4lo_32_evBoxOk 4 ⟨320, 321, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_1 :
    m4lo_32_evBoxOk 4 ⟨321, 323, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_2 :
    m4lo_32_evBoxOk 4 ⟨323, 325, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_3 :
    m4lo_32_evBoxOk 4 ⟨325, 327, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_4 :
    m4lo_32_evBoxOk 4 ⟨327, 329, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_5 :
    m4lo_32_evBoxOk 4 ⟨329, 331, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_6 :
    m4lo_32_evBoxOk 4 ⟨331, 333, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_7 :
    m4lo_32_evBoxOk 4 ⟨333, 335, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_8 :
    m4lo_32_evBoxOk 4 ⟨335, 337, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_9 :
    m4lo_32_evBoxOk 4 ⟨337, 339, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_10 :
    m4lo_32_evBoxOk 4 ⟨339, 341, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_11 :
    m4lo_32_evBoxOk 4 ⟨341, 343, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_12 :
    m4lo_32_evBoxOk 4 ⟨343, 345, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_13 :
    m4lo_32_evBoxOk 4 ⟨345, 347, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_14 :
    m4lo_32_evBoxOk 4 ⟨347, 351, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_15 :
    m4lo_32_evBoxOk 4 ⟨351, 355, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_16 :
    m4lo_32_evBoxOk 4 ⟨355, 359, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_17 :
    m4lo_32_evBoxOk 4 ⟨359, 363, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_18 :
    m4lo_32_evBoxOk 4 ⟨363, 367, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_19 :
    m4lo_32_evBoxOk 4 ⟨367, 371, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_20 :
    m4lo_32_evBoxOk 4 ⟨371, 375, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_21 :
    m4lo_32_evBoxOk 4 ⟨375, 379, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_22 :
    m4lo_32_evBoxOk 4 ⟨379, 383, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_23 :
    m4lo_32_evBoxOk 4 ⟨383, 387, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_24 :
    m4lo_32_evBoxOk 4 ⟨387, 391, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_25 :
    m4lo_32_evBoxOk 4 ⟨391, 395, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_26 :
    m4lo_32_evBoxOk 4 ⟨395, 399, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_27 :
    m4lo_32_evBoxOk 4 ⟨399, 403, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_28 :
    m4lo_32_evBoxOk 4 ⟨403, 407, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_29 :
    m4lo_32_evBoxOk 4 ⟨407, 411, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_30 :
    m4lo_32_evBoxOk 4 ⟨411, 415, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_31 :
    m4lo_32_evBoxOk 4 ⟨415, 419, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_32 :
    m4lo_32_evBoxOk 4 ⟨419, 423, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_33 :
    m4lo_32_evBoxOk 4 ⟨423, 427, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_34 :
    m4lo_32_evBoxOk 4 ⟨427, 431, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_35 :
    m4lo_32_evBoxOk 4 ⟨431, 435, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_36 :
    m4lo_32_evBoxOk 4 ⟨435, 439, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_37 :
    m4lo_32_evBoxOk 4 ⟨439, 443, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_38 :
    m4lo_32_evBoxOk 4 ⟨443, 447, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_39 :
    m4lo_32_evBoxOk 4 ⟨447, 451, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_40 :
    m4lo_32_evBoxOk 4 ⟨451, 455, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_41 :
    m4lo_32_evBoxOk 4 ⟨455, 459, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_42 :
    m4lo_32_evBoxOk 4 ⟨459, 463, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_43 :
    m4lo_32_evBoxOk 4 ⟨463, 467, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_44 :
    m4lo_32_evBoxOk 4 ⟨467, 471, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_45 :
    m4lo_32_evBoxOk 4 ⟨471, 475, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_46 :
    m4lo_32_evBoxOk 4 ⟨475, 479, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_47 :
    m4lo_32_evBoxOk 4 ⟨479, 483, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_48 :
    m4lo_32_evBoxOk 4 ⟨483, 487, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_49 :
    m4lo_32_evBoxOk 4 ⟨487, 491, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_50 :
    m4lo_32_evBoxOk 4 ⟨491, 495, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_51 :
    m4lo_32_evBoxOk 4 ⟨495, 499, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_52 :
    m4lo_32_evBoxOk 4 ⟨499, 503, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_53 :
    m4lo_32_evBoxOk 4 ⟨503, 511, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_54 :
    m4lo_32_evBoxOk 4 ⟨511, 519, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_55 :
    m4lo_32_evBoxOk 4 ⟨519, 527, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_56 :
    m4lo_32_evBoxOk 4 ⟨527, 535, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_57 :
    m4lo_32_evBoxOk 4 ⟨535, 543, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_58 :
    m4lo_32_evBoxOk 4 ⟨543, 551, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_59 :
    m4lo_32_evBoxOk 4 ⟨551, 559, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_60 :
    m4lo_32_evBoxOk 4 ⟨559, 567, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_61 :
    m4lo_32_evBoxOk 4 ⟨567, 575, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_62 :
    m4lo_32_evBoxOk 4 ⟨575, 583, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_63 :
    m4lo_32_evBoxOk 4 ⟨583, 591, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_64 :
    m4lo_32_evBoxOk 4 ⟨591, 599, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_65 :
    m4lo_32_evBoxOk 4 ⟨599, 607, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_66 :
    m4lo_32_evBoxOk 4 ⟨607, 615, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_67 :
    m4lo_32_evBoxOk 4 ⟨615, 631, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_68 :
    m4lo_32_evBoxOk 4 ⟨631, 647, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_69 :
    m4lo_32_evBoxOk 4 ⟨647, 663, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_70 :
    m4lo_32_evBoxOk 4 ⟨663, 679, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_71 :
    m4lo_32_evBoxOk 4 ⟨679, 695, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_72 :
    m4lo_32_evBoxOk 4 ⟨695, 711, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_73 :
    m4lo_32_evBoxOk 4 ⟨711, 727, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_74 :
    m4lo_32_evBoxOk 4 ⟨727, 743, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_75 :
    m4lo_32_evBoxOk 4 ⟨743, 759, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_76 :
    m4lo_32_evBoxOk 4 ⟨759, 775, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_77 :
    m4lo_32_evBoxOk 4 ⟨775, 791, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_78 :
    m4lo_32_evBoxOk 4 ⟨791, 807, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_79 :
    m4lo_32_evBoxOk 4 ⟨807, 823, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_80 :
    m4lo_32_evBoxOk 4 ⟨823, 839, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_81 :
    m4lo_32_evBoxOk 4 ⟨839, 871, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_82 :
    m4lo_32_evBoxOk 4 ⟨871, 903, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_83 :
    m4lo_32_evBoxOk 4 ⟨903, 935, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_84 :
    m4lo_32_evBoxOk 4 ⟨935, 967, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_85 :
    m4lo_32_evBoxOk 4 ⟨967, 999, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_86 :
    m4lo_32_evBoxOk 4 ⟨999, 1031, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_87 :
    m4lo_32_evBoxOk 4 ⟨1031, 1063, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_88 :
    m4lo_32_evBoxOk 4 ⟨1063, 1095, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_89 :
    m4lo_32_evBoxOk 4 ⟨1095, 1127, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_90 :
    m4lo_32_evBoxOk 4 ⟨1127, 1159, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_91 :
    m4lo_32_evBoxOk 4 ⟨1159, 1191, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_92 :
    m4lo_32_evBoxOk 4 ⟨1191, 1223, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_93 :
    m4lo_32_evBoxOk 4 ⟨1223, 1255, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_94 :
    m4lo_32_evBoxOk 4 ⟨1255, 1287, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_95 :
    m4lo_32_evBoxOk 4 ⟨1287, 1319, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_96 :
    m4lo_32_evBoxOk 4 ⟨1319, 1383, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_97 :
    m4lo_32_evBoxOk 4 ⟨1383, 1447, 64, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_98 :
    m4lo_32_evBoxOk 4 ⟨1447, 1511, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_99 :
    m4lo_32_evBoxOk 4 ⟨1511, 1575, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_100 :
    m4lo_32_evBoxOk 4 ⟨1575, 1639, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_101 :
    m4lo_32_evBoxOk 4 ⟨1639, 1703, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_102 :
    m4lo_32_evBoxOk 4 ⟨1703, 1767, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_103 :
    m4lo_32_evBoxOk 4 ⟨1767, 1831, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_104 :
    m4lo_32_evBoxOk 4 ⟨1831, 1895, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_105 :
    m4lo_32_evBoxOk 4 ⟨1895, 1959, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_106 :
    m4lo_32_evBoxOk 4 ⟨1959, 2023, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_107 :
    m4lo_32_evBoxOk 4 ⟨2023, 2087, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_108 :
    m4lo_32_evBoxOk 4 ⟨2087, 2151, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_109 :
    m4lo_32_evBoxOk 4 ⟨2151, 2215, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_110 :
    m4lo_32_evBoxOk 4 ⟨2215, 2279, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_111 :
    m4lo_32_evBoxOk 4 ⟨2279, 2343, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_112 :
    m4lo_32_evBoxOk 4 ⟨2343, 2407, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_113 :
    m4lo_32_evBoxOk 4 ⟨2407, 2535, 64, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_114 :
    m4lo_32_evBoxOk 4 ⟨2535, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      4 40 1
      559 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      4 40 1
      5 1 (m4lo_32_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_59 <|
  hr
private theorem m4lo_32_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      4 40 1
      559 64 m4lo_32_ev4_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev4_114 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4lo_32_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      4 40 1
      5 1 m4lo_32_ev4_boxes = true :=
  m4lo_32_ev4_ok_s0 <|
  m4lo_32_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
