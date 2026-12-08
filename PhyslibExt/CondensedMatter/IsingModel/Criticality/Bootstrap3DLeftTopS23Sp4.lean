/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS23Core

/-!
# Single Spin Chunk 4 for `[0.5044, 0.5048] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS23` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS23_sp10_0 :
    ltS23_boxOk 10 ⟨2816, 2817, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_1 :
    ltS23_boxOk 10 ⟨5634, 5635, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_2 :
    ltS23_boxOk 10 ⟨5635, 5636, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_3 :
    ltS23_boxOk 10 ⟨5636, 5637, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_4 :
    ltS23_boxOk 10 ⟨5637, 5638, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_5 :
    ltS23_boxOk 10 ⟨5638, 5639, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_6 :
    ltS23_boxOk 10 ⟨5639, 5640, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_7 :
    ltS23_boxOk 10 ⟨5640, 5641, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_8 :
    ltS23_boxOk 10 ⟨5641, 5642, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_9 :
    ltS23_boxOk 10 ⟨5642, 5643, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_10 :
    ltS23_boxOk 10 ⟨5643, 5644, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_11 :
    ltS23_boxOk 10 ⟨5644, 5645, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_12 :
    ltS23_boxOk 10 ⟨5645, 5646, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_13 :
    ltS23_boxOk 10 ⟨5646, 5647, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_14 :
    ltS23_boxOk 10 ⟨5647, 5648, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_15 :
    ltS23_boxOk 10 ⟨5648, 5649, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_16 :
    ltS23_boxOk 10 ⟨5649, 5650, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_17 :
    ltS23_boxOk 10 ⟨5650, 5651, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_18 :
    ltS23_boxOk 10 ⟨5651, 5652, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_19 :
    ltS23_boxOk 10 ⟨5652, 5653, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_20 :
    ltS23_boxOk 10 ⟨5653, 5654, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_21 :
    ltS23_boxOk 10 ⟨5654, 5655, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_22 :
    ltS23_boxOk 10 ⟨5655, 5656, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_23 :
    ltS23_boxOk 10 ⟨5656, 5657, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_24 :
    ltS23_boxOk 10 ⟨5657, 5658, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_25 :
    ltS23_boxOk 10 ⟨2829, 2830, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_26 :
    ltS23_boxOk 10 ⟨2830, 2831, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_27 :
    ltS23_boxOk 10 ⟨2831, 2832, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_28 :
    ltS23_boxOk 10 ⟨2832, 2833, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_29 :
    ltS23_boxOk 10 ⟨2833, 2834, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_30 :
    ltS23_boxOk 10 ⟨2834, 2835, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_31 :
    ltS23_boxOk 10 ⟨2835, 2836, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_32 :
    ltS23_boxOk 10 ⟨2836, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_33 :
    ltS23_boxOk 10 ⟨2837, 2838, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_34 :
    ltS23_boxOk 10 ⟨2838, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_35 :
    ltS23_boxOk 10 ⟨2839, 2840, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_36 :
    ltS23_boxOk 10 ⟨2840, 2841, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_37 :
    ltS23_boxOk 10 ⟨2841, 2842, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_38 :
    ltS23_boxOk 10 ⟨2842, 2843, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_39 :
    ltS23_boxOk 10 ⟨2843, 2844, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_40 :
    ltS23_boxOk 10 ⟨2844, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_41 :
    ltS23_boxOk 10 ⟨2845, 2846, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_42 :
    ltS23_boxOk 10 ⟨2846, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_43 :
    ltS23_boxOk 10 ⟨2847, 2848, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_44 :
    ltS23_boxOk 10 ⟨1424, 1425, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_45 :
    ltS23_boxOk 10 ⟨1425, 1426, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_46 :
    ltS23_boxOk 10 ⟨1426, 1427, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_47 :
    ltS23_boxOk 10 ⟨1427, 1428, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_48 :
    ltS23_boxOk 10 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_49 :
    ltS23_boxOk 10 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_50 :
    ltS23_boxOk 10 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_51 :
    ltS23_boxOk 10 ⟨1431, 1432, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_52 :
    ltS23_boxOk 10 ⟨1432, 1433, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_53 :
    ltS23_boxOk 10 ⟨1433, 1434, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_54 :
    ltS23_boxOk 10 ⟨1434, 1435, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_55 :
    ltS23_boxOk 10 ⟨1435, 1436, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_56 :
    ltS23_boxOk 10 ⟨1436, 1437, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_57 :
    ltS23_boxOk 10 ⟨1437, 1438, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_58 :
    ltS23_boxOk 10 ⟨1438, 1439, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_59 :
    ltS23_boxOk 10 ⟨1439, 1440, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_60 :
    ltS23_boxOk 10 ⟨1440, 1441, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_61 :
    ltS23_boxOk 10 ⟨1441, 1442, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_62 :
    ltS23_boxOk 10 ⟨1442, 1443, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_63 :
    ltS23_boxOk 10 ⟨1443, 1444, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_64 :
    ltS23_boxOk 10 ⟨1444, 1445, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_65 :
    ltS23_boxOk 10 ⟨1445, 1446, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_66 :
    ltS23_boxOk 10 ⟨1446, 1447, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_67 :
    ltS23_boxOk 10 ⟨1447, 1448, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_68 :
    ltS23_boxOk 10 ⟨1448, 1449, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_69 :
    ltS23_boxOk 10 ⟨1449, 1450, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_70 :
    ltS23_boxOk 10 ⟨1450, 1451, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_71 :
    ltS23_boxOk 10 ⟨1451, 1452, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_72 :
    ltS23_boxOk 10 ⟨1452, 1453, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_73 :
    ltS23_boxOk 10 ⟨1453, 1454, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_74 :
    ltS23_boxOk 10 ⟨1454, 1455, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_75 :
    ltS23_boxOk 10 ⟨1455, 1456, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_76 :
    ltS23_boxOk 10 ⟨728, 729, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_77 :
    ltS23_boxOk 10 ⟨729, 730, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_78 :
    ltS23_boxOk 10 ⟨730, 731, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_79 :
    ltS23_boxOk 10 ⟨731, 732, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_80 :
    ltS23_boxOk 10 ⟨732, 733, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_81 :
    ltS23_boxOk 10 ⟨733, 734, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_82 :
    ltS23_boxOk 10 ⟨734, 735, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_83 :
    ltS23_boxOk 10 ⟨735, 736, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_84 :
    ltS23_boxOk 10 ⟨736, 737, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_85 :
    ltS23_boxOk 10 ⟨737, 738, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_86 :
    ltS23_boxOk 10 ⟨738, 739, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_87 :
    ltS23_boxOk 10 ⟨739, 740, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_88 :
    ltS23_boxOk 10 ⟨740, 741, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_89 :
    ltS23_boxOk 10 ⟨741, 742, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_90 :
    ltS23_boxOk 10 ⟨742, 743, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_91 :
    ltS23_boxOk 10 ⟨743, 744, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_92 :
    ltS23_boxOk 10 ⟨744, 745, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_93 :
    ltS23_boxOk 10 ⟨745, 746, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_94 :
    ltS23_boxOk 10 ⟨746, 747, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_95 :
    ltS23_boxOk 10 ⟨747, 748, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_96 :
    ltS23_boxOk 10 ⟨748, 749, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_97 :
    ltS23_boxOk 10 ⟨749, 750, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_98 :
    ltS23_boxOk 10 ⟨750, 751, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_99 :
    ltS23_boxOk 10 ⟨751, 752, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_100 :
    ltS23_boxOk 10 ⟨752, 753, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_101 :
    ltS23_boxOk 10 ⟨753, 754, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_102 :
    ltS23_boxOk 10 ⟨754, 755, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_103 :
    ltS23_boxOk 10 ⟨755, 756, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_104 :
    ltS23_boxOk 10 ⟨756, 757, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_105 :
    ltS23_boxOk 10 ⟨757, 758, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_106 :
    ltS23_boxOk 10 ⟨758, 759, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_107 :
    ltS23_boxOk 10 ⟨759, 760, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_108 :
    ltS23_boxOk 10 ⟨760, 761, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_109 :
    ltS23_boxOk 10 ⟨761, 762, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_110 :
    ltS23_boxOk 10 ⟨762, 763, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_111 :
    ltS23_boxOk 10 ⟨763, 764, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_112 :
    ltS23_boxOk 10 ⟨764, 765, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_113 :
    ltS23_boxOk 10 ⟨765, 766, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_114 :
    ltS23_boxOk 10 ⟨766, 767, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_115 :
    ltS23_boxOk 10 ⟨767, 768, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_116 :
    ltS23_boxOk 10 ⟨768, 769, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_117 :
    ltS23_boxOk 10 ⟨769, 770, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_118 :
    ltS23_boxOk 10 ⟨770, 771, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_119 :
    ltS23_boxOk 10 ⟨771, 772, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_120 :
    ltS23_boxOk 10 ⟨772, 773, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_121 :
    ltS23_boxOk 10 ⟨773, 774, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_122 :
    ltS23_boxOk 10 ⟨774, 775, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_123 :
    ltS23_boxOk 10 ⟨775, 776, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_124 :
    ltS23_boxOk 10 ⟨776, 777, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_125 :
    ltS23_boxOk 10 ⟨777, 778, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_126 :
    ltS23_boxOk 10 ⟨778, 779, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_127 :
    ltS23_boxOk 10 ⟨779, 780, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_128 :
    ltS23_boxOk 10 ⟨780, 781, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_129 :
    ltS23_boxOk 10 ⟨781, 782, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_130 :
    ltS23_boxOk 10 ⟨782, 783, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_131 :
    ltS23_boxOk 10 ⟨783, 784, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_132 :
    ltS23_boxOk 10 ⟨784, 785, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_133 :
    ltS23_boxOk 10 ⟨785, 786, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_134 :
    ltS23_boxOk 10 ⟨786, 787, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_135 :
    ltS23_boxOk 10 ⟨787, 788, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_136 :
    ltS23_boxOk 10 ⟨788, 789, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_137 :
    ltS23_boxOk 10 ⟨789, 790, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_138 :
    ltS23_boxOk 10 ⟨790, 791, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_139 :
    ltS23_boxOk 10 ⟨791, 792, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_140 :
    ltS23_boxOk 10 ⟨792, 793, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_141 :
    ltS23_boxOk 10 ⟨793, 794, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_142 :
    ltS23_boxOk 10 ⟨794, 795, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_143 :
    ltS23_boxOk 10 ⟨795, 796, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_144 :
    ltS23_boxOk 10 ⟨796, 797, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_145 :
    ltS23_boxOk 10 ⟨797, 798, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_146 :
    ltS23_boxOk 10 ⟨798, 799, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_147 :
    ltS23_boxOk 10 ⟨799, 800, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_148 :
    ltS23_boxOk 10 ⟨800, 801, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_149 :
    ltS23_boxOk 10 ⟨801, 802, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_150 :
    ltS23_boxOk 10 ⟨802, 803, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_151 :
    ltS23_boxOk 10 ⟨803, 804, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_152 :
    ltS23_boxOk 10 ⟨804, 805, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_153 :
    ltS23_boxOk 10 ⟨805, 806, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_154 :
    ltS23_boxOk 10 ⟨806, 807, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_155 :
    ltS23_boxOk 10 ⟨807, 808, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_156 :
    ltS23_boxOk 10 ⟨808, 809, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_157 :
    ltS23_boxOk 10 ⟨809, 810, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_158 :
    ltS23_boxOk 10 ⟨405, 406, 32, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_159 :
    ltS23_boxOk 10 ⟨406, 407, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_160 :
    ltS23_boxOk 10 ⟨407, 408, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_161 :
    ltS23_boxOk 10 ⟨408, 409, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_162 :
    ltS23_boxOk 10 ⟨409, 410, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_163 :
    ltS23_boxOk 10 ⟨410, 411, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_164 :
    ltS23_boxOk 10 ⟨411, 412, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_165 :
    ltS23_boxOk 10 ⟨412, 413, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_166 :
    ltS23_boxOk 10 ⟨413, 414, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_167 :
    ltS23_boxOk 10 ⟨414, 415, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_168 :
    ltS23_boxOk 10 ⟨415, 416, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_169 :
    ltS23_boxOk 10 ⟨416, 417, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_170 :
    ltS23_boxOk 10 ⟨417, 418, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_171 :
    ltS23_boxOk 10 ⟨418, 419, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_172 :
    ltS23_boxOk 10 ⟨419, 420, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_173 :
    ltS23_boxOk 10 ⟨420, 421, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_174 :
    ltS23_boxOk 10 ⟨421, 422, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_175 :
    ltS23_boxOk 10 ⟨422, 423, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_176 :
    ltS23_boxOk 10 ⟨423, 424, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_177 :
    ltS23_boxOk 10 ⟨424, 425, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_178 :
    ltS23_boxOk 10 ⟨425, 426, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_179 :
    ltS23_boxOk 10 ⟨426, 427, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_180 :
    ltS23_boxOk 10 ⟨427, 428, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_181 :
    ltS23_boxOk 10 ⟨428, 429, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_182 :
    ltS23_boxOk 10 ⟨429, 430, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_183 :
    ltS23_boxOk 10 ⟨430, 431, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_184 :
    ltS23_boxOk 10 ⟨431, 432, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_185 :
    ltS23_boxOk 10 ⟨432, 433, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_186 :
    ltS23_boxOk 10 ⟨433, 434, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_187 :
    ltS23_boxOk 10 ⟨434, 435, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_188 :
    ltS23_boxOk 10 ⟨435, 436, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_189 :
    ltS23_boxOk 10 ⟨436, 437, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_190 :
    ltS23_boxOk 10 ⟨437, 438, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_191 :
    ltS23_boxOk 10 ⟨438, 439, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_192 :
    ltS23_boxOk 10 ⟨439, 440, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_193 :
    ltS23_boxOk 10 ⟨440, 441, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_194 :
    ltS23_boxOk 10 ⟨441, 442, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_195 :
    ltS23_boxOk 10 ⟨442, 443, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_196 :
    ltS23_boxOk 10 ⟨443, 444, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_197 :
    ltS23_boxOk 10 ⟨222, 223, 16, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_198 :
    ltS23_boxOk 10 ⟨223, 224, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_199 :
    ltS23_boxOk 10 ⟨224, 225, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_200 :
    ltS23_boxOk 10 ⟨225, 226, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_201 :
    ltS23_boxOk 10 ⟨226, 227, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_202 :
    ltS23_boxOk 10 ⟨227, 228, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_203 :
    ltS23_boxOk 10 ⟨228, 229, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_204 :
    ltS23_boxOk 10 ⟨229, 230, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_205 :
    ltS23_boxOk 10 ⟨230, 231, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_206 :
    ltS23_boxOk 10 ⟨231, 232, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_207 :
    ltS23_boxOk 10 ⟨232, 233, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_208 :
    ltS23_boxOk 10 ⟨233, 234, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_209 :
    ltS23_boxOk 10 ⟨234, 235, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_210 :
    ltS23_boxOk 10 ⟨235, 236, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_211 :
    ltS23_boxOk 10 ⟨236, 237, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_212 :
    ltS23_boxOk 10 ⟨237, 238, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_213 :
    ltS23_boxOk 10 ⟨238, 239, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_214 :
    ltS23_boxOk 10 ⟨239, 240, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_215 :
    ltS23_boxOk 10 ⟨240, 241, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_216 :
    ltS23_boxOk 10 ⟨241, 242, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_217 :
    ltS23_boxOk 10 ⟨242, 243, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_218 :
    ltS23_boxOk 10 ⟨243, 244, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_219 :
    ltS23_boxOk 10 ⟨244, 245, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_220 :
    ltS23_boxOk 10 ⟨245, 246, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_221 :
    ltS23_boxOk 10 ⟨246, 247, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_222 :
    ltS23_boxOk 10 ⟨247, 248, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_223 :
    ltS23_boxOk 10 ⟨248, 249, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_224 :
    ltS23_boxOk 10 ⟨249, 250, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_225 :
    ltS23_boxOk 10 ⟨250, 251, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_226 :
    ltS23_boxOk 10 ⟨251, 252, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_227 :
    ltS23_boxOk 10 ⟨252, 253, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_228 :
    ltS23_boxOk 10 ⟨253, 254, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_229 :
    ltS23_boxOk 10 ⟨254, 255, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_230 :
    ltS23_boxOk 10 ⟨255, 257, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_231 :
    ltS23_boxOk 10 ⟨257, 259, 16, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_232 :
    ltS23_boxOk 10 ⟨259, 261, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_233 :
    ltS23_boxOk 10 ⟨261, 263, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_234 :
    ltS23_boxOk 10 ⟨263, 265, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_235 :
    ltS23_boxOk 10 ⟨265, 267, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_236 :
    ltS23_boxOk 10 ⟨267, 269, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_237 :
    ltS23_boxOk 10 ⟨269, 271, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_238 :
    ltS23_boxOk 10 ⟨271, 273, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_239 :
    ltS23_boxOk 10 ⟨273, 275, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_240 :
    ltS23_boxOk 10 ⟨275, 277, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_241 :
    ltS23_boxOk 10 ⟨277, 279, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_242 :
    ltS23_boxOk 10 ⟨279, 281, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_243 :
    ltS23_boxOk 10 ⟨281, 283, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_244 :
    ltS23_boxOk 10 ⟨283, 285, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_245 :
    ltS23_boxOk 10 ⟨285, 287, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_246 :
    ltS23_boxOk 10 ⟨287, 289, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_247 :
    ltS23_boxOk 10 ⟨289, 291, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_248 :
    ltS23_boxOk 10 ⟨291, 293, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_249 :
    ltS23_boxOk 10 ⟨293, 295, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_250 :
    ltS23_boxOk 10 ⟨295, 297, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_251 :
    ltS23_boxOk 10 ⟨297, 299, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_252 :
    ltS23_boxOk 10 ⟨299, 301, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_253 :
    ltS23_boxOk 10 ⟨301, 303, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_254 :
    ltS23_boxOk 10 ⟨303, 305, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_255 :
    ltS23_boxOk 10 ⟨305, 307, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_256 :
    ltS23_boxOk 10 ⟨307, 309, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_257 :
    ltS23_boxOk 10 ⟨309, 311, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_258 :
    ltS23_boxOk 10 ⟨311, 315, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_259 :
    ltS23_boxOk 10 ⟨315, 319, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_260 :
    ltS23_boxOk 10 ⟨319, 323, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_261 :
    ltS23_boxOk 10 ⟨323, 327, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_262 :
    ltS23_boxOk 10 ⟨327, 331, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_263 :
    ltS23_boxOk 10 ⟨331, 335, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_264 :
    ltS23_boxOk 10 ⟨335, 339, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_265 :
    ltS23_boxOk 10 ⟨339, 343, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_266 :
    ltS23_boxOk 10 ⟨343, 347, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_267 :
    ltS23_boxOk 10 ⟨347, 351, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_268 :
    ltS23_boxOk 10 ⟨351, 355, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_269 :
    ltS23_boxOk 10 ⟨355, 359, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_270 :
    ltS23_boxOk 10 ⟨359, 363, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_271 :
    ltS23_boxOk 10 ⟨363, 367, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_272 :
    ltS23_boxOk 10 ⟨367, 371, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_273 :
    ltS23_boxOk 10 ⟨371, 375, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_274 :
    ltS23_boxOk 10 ⟨375, 379, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_275 :
    ltS23_boxOk 10 ⟨379, 383, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_276 :
    ltS23_boxOk 10 ⟨383, 387, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_277 :
    ltS23_boxOk 10 ⟨387, 391, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_278 :
    ltS23_boxOk 10 ⟨391, 395, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_279 :
    ltS23_boxOk 10 ⟨395, 399, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_280 :
    ltS23_boxOk 10 ⟨399, 403, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_281 :
    ltS23_boxOk 10 ⟨403, 411, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_282 :
    ltS23_boxOk 10 ⟨411, 419, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_283 :
    ltS23_boxOk 10 ⟨419, 427, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_284 :
    ltS23_boxOk 10 ⟨427, 435, 16, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_285 :
    ltS23_boxOk 10 ⟨435, 443, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_286 :
    ltS23_boxOk 10 ⟨443, 451, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_287 :
    ltS23_boxOk 10 ⟨451, 459, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_288 :
    ltS23_boxOk 10 ⟨459, 467, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_289 :
    ltS23_boxOk 10 ⟨467, 475, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_290 :
    ltS23_boxOk 10 ⟨475, 483, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_291 :
    ltS23_boxOk 10 ⟨483, 491, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_292 :
    ltS23_boxOk 10 ⟨491, 499, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_293 :
    ltS23_boxOk 10 ⟨499, 507, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_294 :
    ltS23_boxOk 10 ⟨507, 515, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_295 :
    ltS23_boxOk 10 ⟨515, 523, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_296 :
    ltS23_boxOk 10 ⟨523, 531, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_297 :
    ltS23_boxOk 10 ⟨531, 539, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_298 :
    ltS23_boxOk 10 ⟨539, 547, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_299 :
    ltS23_boxOk 10 ⟨547, 555, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_300 :
    ltS23_boxOk 10 ⟨555, 563, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_301 :
    ltS23_boxOk 10 ⟨563, 571, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_302 :
    ltS23_boxOk 10 ⟨571, 587, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_303 :
    ltS23_boxOk 10 ⟨587, 603, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_304 :
    ltS23_boxOk 10 ⟨603, 619, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_305 :
    ltS23_boxOk 10 ⟨619, 635, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_306 :
    ltS23_boxOk 10 ⟨635, 651, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_307 :
    ltS23_boxOk 10 ⟨651, 667, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_308 :
    ltS23_boxOk 10 ⟨667, 683, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_309 :
    ltS23_boxOk 10 ⟨683, 699, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_310 :
    ltS23_boxOk 10 ⟨699, 715, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_311 :
    ltS23_boxOk 10 ⟨715, 731, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_312 :
    ltS23_boxOk 10 ⟨731, 747, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_313 :
    ltS23_boxOk 10 ⟨747, 763, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_314 :
    ltS23_boxOk 10 ⟨763, 779, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_315 :
    ltS23_boxOk 10 ⟨779, 795, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_316 :
    ltS23_boxOk 10 ⟨795, 811, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_317 :
    ltS23_boxOk 10 ⟨811, 827, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_318 :
    ltS23_boxOk 10 ⟨827, 843, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_319 :
    ltS23_boxOk 10 ⟨843, 859, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_320 :
    ltS23_boxOk 10 ⟨859, 875, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_321 :
    ltS23_boxOk 10 ⟨875, 891, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_322 :
    ltS23_boxOk 10 ⟨891, 923, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_323 :
    ltS23_boxOk 10 ⟨1846, 1883, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_324 :
    ltS23_boxOk 10 ⟨1883, 1920, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      10 60 1
      1440 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      10 60 1
      11 1 (ltS23_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_59 <|
  hr
private theorem ltS23_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      10 60 1
      772 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      10 60 1
      1440 128 (ltS23_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_119 <|
  hr
private theorem ltS23_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      10 60 1
      427 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      10 60 1
      772 64 (ltS23_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_179 <|
  hr
private theorem ltS23_sp10_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      10 60 1
      275 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      10 60 1
      427 32 (ltS23_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_239 <|
  hr
private theorem ltS23_sp10_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      10 60 1
      555 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      10 60 1
      275 16 (ltS23_sp10_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_299 <|
  hr
private theorem ltS23_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      10 60 1
      555 16 ltS23_sp10_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp10_324 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS23_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      10 60 1
      11 1 ltS23_sp10_boxes = true :=
  ltS23_sp10_ok_s0 <|
  ltS23_sp10_ok_s1 <|
  ltS23_sp10_ok_s2 <|
  ltS23_sp10_ok_s3 <|
  ltS23_sp10_ok_s4 <|
  ltS23_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
