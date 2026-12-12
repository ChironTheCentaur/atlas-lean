/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo28Core

/-!
# Mixed Even Chunk 2 for `[0.508,0.509]x[1.15,1.1575]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m4lo_28` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_28_ev4_0 :
    m4lo_28_evBoxOk 4 ⟨320, 321, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_1 :
    m4lo_28_evBoxOk 4 ⟨321, 322, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_2 :
    m4lo_28_evBoxOk 4 ⟨322, 323, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_3 :
    m4lo_28_evBoxOk 4 ⟨323, 324, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_4 :
    m4lo_28_evBoxOk 4 ⟨324, 325, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_5 :
    m4lo_28_evBoxOk 4 ⟨325, 326, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_6 :
    m4lo_28_evBoxOk 4 ⟨326, 327, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_7 :
    m4lo_28_evBoxOk 4 ⟨327, 328, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_8 :
    m4lo_28_evBoxOk 4 ⟨656, 657, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_9 :
    m4lo_28_evBoxOk 4 ⟨657, 658, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_10 :
    m4lo_28_evBoxOk 4 ⟨658, 659, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_11 :
    m4lo_28_evBoxOk 4 ⟨659, 661, 128, 18, 7, 2⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_12 :
    m4lo_28_evBoxOk 4 ⟨661, 663, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_13 :
    m4lo_28_evBoxOk 4 ⟨663, 665, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_14 :
    m4lo_28_evBoxOk 4 ⟨665, 667, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_15 :
    m4lo_28_evBoxOk 4 ⟨667, 669, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_16 :
    m4lo_28_evBoxOk 4 ⟨669, 671, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_17 :
    m4lo_28_evBoxOk 4 ⟨671, 675, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_18 :
    m4lo_28_evBoxOk 4 ⟨675, 679, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_19 :
    m4lo_28_evBoxOk 4 ⟨679, 683, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_20 :
    m4lo_28_evBoxOk 4 ⟨683, 687, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_21 :
    m4lo_28_evBoxOk 4 ⟨687, 691, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_22 :
    m4lo_28_evBoxOk 4 ⟨691, 695, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_23 :
    m4lo_28_evBoxOk 4 ⟨695, 699, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_24 :
    m4lo_28_evBoxOk 4 ⟨699, 707, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_25 :
    m4lo_28_evBoxOk 4 ⟨707, 715, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_26 :
    m4lo_28_evBoxOk 4 ⟨715, 723, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_27 :
    m4lo_28_evBoxOk 4 ⟨723, 731, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_28 :
    m4lo_28_evBoxOk 4 ⟨731, 739, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_29 :
    m4lo_28_evBoxOk 4 ⟨739, 747, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_30 :
    m4lo_28_evBoxOk 4 ⟨747, 755, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_31 :
    m4lo_28_evBoxOk 4 ⟨755, 763, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_32 :
    m4lo_28_evBoxOk 4 ⟨763, 771, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_33 :
    m4lo_28_evBoxOk 4 ⟨771, 779, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_34 :
    m4lo_28_evBoxOk 4 ⟨779, 787, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_35 :
    m4lo_28_evBoxOk 4 ⟨787, 795, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_36 :
    m4lo_28_evBoxOk 4 ⟨795, 803, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_37 :
    m4lo_28_evBoxOk 4 ⟨803, 811, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_38 :
    m4lo_28_evBoxOk 4 ⟨811, 819, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_39 :
    m4lo_28_evBoxOk 4 ⟨819, 827, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_40 :
    m4lo_28_evBoxOk 4 ⟨827, 835, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_41 :
    m4lo_28_evBoxOk 4 ⟨835, 843, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_42 :
    m4lo_28_evBoxOk 4 ⟨843, 851, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_43 :
    m4lo_28_evBoxOk 4 ⟨851, 859, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_44 :
    m4lo_28_evBoxOk 4 ⟨859, 867, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_45 :
    m4lo_28_evBoxOk 4 ⟨867, 875, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_46 :
    m4lo_28_evBoxOk 4 ⟨875, 883, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_47 :
    m4lo_28_evBoxOk 4 ⟨883, 891, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_48 :
    m4lo_28_evBoxOk 4 ⟨891, 899, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_49 :
    m4lo_28_evBoxOk 4 ⟨899, 907, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_50 :
    m4lo_28_evBoxOk 4 ⟨907, 915, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_51 :
    m4lo_28_evBoxOk 4 ⟨915, 923, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_52 :
    m4lo_28_evBoxOk 4 ⟨923, 931, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_53 :
    m4lo_28_evBoxOk 4 ⟨931, 939, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_54 :
    m4lo_28_evBoxOk 4 ⟨939, 947, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_55 :
    m4lo_28_evBoxOk 4 ⟨947, 955, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_56 :
    m4lo_28_evBoxOk 4 ⟨955, 963, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_57 :
    m4lo_28_evBoxOk 4 ⟨963, 979, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_58 :
    m4lo_28_evBoxOk 4 ⟨979, 995, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_59 :
    m4lo_28_evBoxOk 4 ⟨995, 1011, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_60 :
    m4lo_28_evBoxOk 4 ⟨1011, 1027, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_61 :
    m4lo_28_evBoxOk 4 ⟨1027, 1043, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_62 :
    m4lo_28_evBoxOk 4 ⟨1043, 1059, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_63 :
    m4lo_28_evBoxOk 4 ⟨1059, 1075, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_64 :
    m4lo_28_evBoxOk 4 ⟨1075, 1091, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_65 :
    m4lo_28_evBoxOk 4 ⟨1091, 1107, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_66 :
    m4lo_28_evBoxOk 4 ⟨1107, 1123, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_67 :
    m4lo_28_evBoxOk 4 ⟨1123, 1139, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_68 :
    m4lo_28_evBoxOk 4 ⟨1139, 1155, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_69 :
    m4lo_28_evBoxOk 4 ⟨1155, 1171, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_70 :
    m4lo_28_evBoxOk 4 ⟨1171, 1187, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_71 :
    m4lo_28_evBoxOk 4 ⟨1187, 1203, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_72 :
    m4lo_28_evBoxOk 4 ⟨1203, 1235, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_73 :
    m4lo_28_evBoxOk 4 ⟨1235, 1267, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_74 :
    m4lo_28_evBoxOk 4 ⟨1267, 1299, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_75 :
    m4lo_28_evBoxOk 4 ⟨1299, 1331, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_76 :
    m4lo_28_evBoxOk 4 ⟨1331, 1363, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_77 :
    m4lo_28_evBoxOk 4 ⟨1363, 1395, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_78 :
    m4lo_28_evBoxOk 4 ⟨1395, 1427, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_79 :
    m4lo_28_evBoxOk 4 ⟨1427, 1459, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_80 :
    m4lo_28_evBoxOk 4 ⟨1459, 1491, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_81 :
    m4lo_28_evBoxOk 4 ⟨1491, 1523, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_82 :
    m4lo_28_evBoxOk 4 ⟨1523, 1555, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_83 :
    m4lo_28_evBoxOk 4 ⟨1555, 1587, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_84 :
    m4lo_28_evBoxOk 4 ⟨1587, 1619, 128, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_85 :
    m4lo_28_evBoxOk 4 ⟨1619, 1651, 128, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_86 :
    m4lo_28_evBoxOk 4 ⟨1651, 1715, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_87 :
    m4lo_28_evBoxOk 4 ⟨1715, 1779, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_88 :
    m4lo_28_evBoxOk 4 ⟨1779, 1843, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_89 :
    m4lo_28_evBoxOk 4 ⟨1843, 1907, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_90 :
    m4lo_28_evBoxOk 4 ⟨1907, 1971, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_91 :
    m4lo_28_evBoxOk 4 ⟨1971, 2035, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_92 :
    m4lo_28_evBoxOk 4 ⟨2035, 2099, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_93 :
    m4lo_28_evBoxOk 4 ⟨2099, 2163, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_94 :
    m4lo_28_evBoxOk 4 ⟨2163, 2227, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_95 :
    m4lo_28_evBoxOk 4 ⟨2227, 2291, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_96 :
    m4lo_28_evBoxOk 4 ⟨2291, 2355, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_97 :
    m4lo_28_evBoxOk 4 ⟨2355, 2419, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_98 :
    m4lo_28_evBoxOk 4 ⟨2419, 2483, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_99 :
    m4lo_28_evBoxOk 4 ⟨2483, 2547, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_100 :
    m4lo_28_evBoxOk 4 ⟨2547, 2611, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_101 :
    m4lo_28_evBoxOk 4 ⟨2611, 2739, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_102 :
    m4lo_28_evBoxOk 4 ⟨2739, 2867, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_103 :
    m4lo_28_evBoxOk 4 ⟨2867, 2995, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_104 :
    m4lo_28_evBoxOk 4 ⟨2995, 3123, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_105 :
    m4lo_28_evBoxOk 4 ⟨3123, 3251, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_106 :
    m4lo_28_evBoxOk 4 ⟨3251, 3379, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_107 :
    m4lo_28_evBoxOk 4 ⟨3379, 3507, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_108 :
    m4lo_28_evBoxOk 4 ⟨3507, 3635, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_109 :
    m4lo_28_evBoxOk 4 ⟨3635, 3763, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_110 :
    m4lo_28_evBoxOk 4 ⟨3763, 3891, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_111 :
    m4lo_28_evBoxOk 4 ⟨3891, 4019, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_112 :
    m4lo_28_evBoxOk 4 ⟨4019, 4147, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_113 :
    m4lo_28_evBoxOk 4 ⟨4147, 4275, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_114 :
    m4lo_28_evBoxOk 4 ⟨4275, 4403, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_115 :
    m4lo_28_evBoxOk 4 ⟨4403, 4531, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_116 :
    m4lo_28_evBoxOk 4 ⟨4531, 4659, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_117 :
    m4lo_28_evBoxOk 4 ⟨4659, 4787, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_118 :
    m4lo_28_evBoxOk 4 ⟨4787, 5043, 128, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_119 :
    m4lo_28_evBoxOk 4 ⟨5043, 5120, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4lo_28_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_28_m11 m4lo_28_m12 m4lo_28_m22
      m4lo_28_m11Col m4lo_28_m12Col m4lo_28_m22Col
      m4lo_28_hsI m4lo_28_hσI m4lo_28_heI
      4 40 1
      1011 128 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_28_m11 m4lo_28_m12 m4lo_28_m22
      m4lo_28_m11Col m4lo_28_m12Col m4lo_28_m22Col
      m4lo_28_hsI m4lo_28_hσI m4lo_28_heI
      4 40 1
      5 1 (m4lo_28_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_59 <|
  hr
private theorem m4lo_28_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_28_m11 m4lo_28_m12 m4lo_28_m22
      m4lo_28_m11Col m4lo_28_m12Col m4lo_28_m22Col
      m4lo_28_hsI m4lo_28_hσI m4lo_28_heI
      4 40 1
      1011 128 m4lo_28_ev4_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_28_ev4_119 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4lo_28_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_28_m11 m4lo_28_m12 m4lo_28_m22
      m4lo_28_m11Col m4lo_28_m12Col m4lo_28_m22Col
      m4lo_28_hsI m4lo_28_hσI m4lo_28_heI
      4 40 1
      5 1 m4lo_28_ev4_boxes = true :=
  m4lo_28_ev4_ok_s0 <|
  m4lo_28_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
