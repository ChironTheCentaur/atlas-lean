/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS24Core

/-!
# Single Spin Chunk 4 for `[0.5048, 0.5051] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS24` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS24_sp10_0 :
    ltS24_boxOk 10 ⟨5632, 5633, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_1 :
    ltS24_boxOk 10 ⟨5633, 5634, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_2 :
    ltS24_boxOk 10 ⟨5634, 5635, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_3 :
    ltS24_boxOk 10 ⟨5635, 5636, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_4 :
    ltS24_boxOk 10 ⟨5636, 5637, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_5 :
    ltS24_boxOk 10 ⟨5637, 5638, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_6 :
    ltS24_boxOk 10 ⟨5638, 5639, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_7 :
    ltS24_boxOk 10 ⟨5639, 5640, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_8 :
    ltS24_boxOk 10 ⟨5640, 5641, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_9 :
    ltS24_boxOk 10 ⟨5641, 5642, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_10 :
    ltS24_boxOk 10 ⟨5642, 5643, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_11 :
    ltS24_boxOk 10 ⟨5643, 5644, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_12 :
    ltS24_boxOk 10 ⟨5644, 5645, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_13 :
    ltS24_boxOk 10 ⟨5645, 5646, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_14 :
    ltS24_boxOk 10 ⟨5646, 5647, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_15 :
    ltS24_boxOk 10 ⟨5647, 5648, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_16 :
    ltS24_boxOk 10 ⟨5648, 5649, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_17 :
    ltS24_boxOk 10 ⟨5649, 5650, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_18 :
    ltS24_boxOk 10 ⟨5650, 5651, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_19 :
    ltS24_boxOk 10 ⟨5651, 5652, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_20 :
    ltS24_boxOk 10 ⟨5652, 5653, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_21 :
    ltS24_boxOk 10 ⟨5653, 5654, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_22 :
    ltS24_boxOk 10 ⟨5654, 5655, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_23 :
    ltS24_boxOk 10 ⟨5655, 5656, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_24 :
    ltS24_boxOk 10 ⟨5656, 5657, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_25 :
    ltS24_boxOk 10 ⟨5657, 5658, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_26 :
    ltS24_boxOk 10 ⟨5658, 5659, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_27 :
    ltS24_boxOk 10 ⟨5659, 5660, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_28 :
    ltS24_boxOk 10 ⟨2830, 2831, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_29 :
    ltS24_boxOk 10 ⟨2831, 2832, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_30 :
    ltS24_boxOk 10 ⟨2832, 2833, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_31 :
    ltS24_boxOk 10 ⟨2833, 2834, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_32 :
    ltS24_boxOk 10 ⟨2834, 2835, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_33 :
    ltS24_boxOk 10 ⟨2835, 2836, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_34 :
    ltS24_boxOk 10 ⟨2836, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_35 :
    ltS24_boxOk 10 ⟨2837, 2838, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_36 :
    ltS24_boxOk 10 ⟨2838, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_37 :
    ltS24_boxOk 10 ⟨2839, 2840, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_38 :
    ltS24_boxOk 10 ⟨2840, 2841, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_39 :
    ltS24_boxOk 10 ⟨2841, 2842, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_40 :
    ltS24_boxOk 10 ⟨2842, 2843, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_41 :
    ltS24_boxOk 10 ⟨2843, 2844, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_42 :
    ltS24_boxOk 10 ⟨2844, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_43 :
    ltS24_boxOk 10 ⟨2845, 2846, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_44 :
    ltS24_boxOk 10 ⟨2846, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_45 :
    ltS24_boxOk 10 ⟨2847, 2848, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_46 :
    ltS24_boxOk 10 ⟨1424, 1425, 128, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_47 :
    ltS24_boxOk 10 ⟨1425, 1426, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_48 :
    ltS24_boxOk 10 ⟨1426, 1427, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_49 :
    ltS24_boxOk 10 ⟨1427, 1428, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_50 :
    ltS24_boxOk 10 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_51 :
    ltS24_boxOk 10 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_52 :
    ltS24_boxOk 10 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_53 :
    ltS24_boxOk 10 ⟨1431, 1432, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_54 :
    ltS24_boxOk 10 ⟨1432, 1433, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_55 :
    ltS24_boxOk 10 ⟨1433, 1434, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_56 :
    ltS24_boxOk 10 ⟨1434, 1435, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_57 :
    ltS24_boxOk 10 ⟨1435, 1436, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_58 :
    ltS24_boxOk 10 ⟨1436, 1437, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_59 :
    ltS24_boxOk 10 ⟨1437, 1438, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_60 :
    ltS24_boxOk 10 ⟨1438, 1439, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_61 :
    ltS24_boxOk 10 ⟨1439, 1440, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_62 :
    ltS24_boxOk 10 ⟨1440, 1441, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_63 :
    ltS24_boxOk 10 ⟨1441, 1442, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_64 :
    ltS24_boxOk 10 ⟨1442, 1443, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_65 :
    ltS24_boxOk 10 ⟨1443, 1444, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_66 :
    ltS24_boxOk 10 ⟨1444, 1445, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_67 :
    ltS24_boxOk 10 ⟨1445, 1446, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_68 :
    ltS24_boxOk 10 ⟨1446, 1447, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_69 :
    ltS24_boxOk 10 ⟨1447, 1448, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_70 :
    ltS24_boxOk 10 ⟨1448, 1449, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_71 :
    ltS24_boxOk 10 ⟨1449, 1450, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_72 :
    ltS24_boxOk 10 ⟨1450, 1451, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_73 :
    ltS24_boxOk 10 ⟨1451, 1452, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_74 :
    ltS24_boxOk 10 ⟨1452, 1453, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_75 :
    ltS24_boxOk 10 ⟨1453, 1454, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_76 :
    ltS24_boxOk 10 ⟨1454, 1455, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_77 :
    ltS24_boxOk 10 ⟨1455, 1456, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_78 :
    ltS24_boxOk 10 ⟨728, 729, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_79 :
    ltS24_boxOk 10 ⟨729, 730, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_80 :
    ltS24_boxOk 10 ⟨730, 731, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_81 :
    ltS24_boxOk 10 ⟨731, 732, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_82 :
    ltS24_boxOk 10 ⟨732, 733, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_83 :
    ltS24_boxOk 10 ⟨733, 734, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_84 :
    ltS24_boxOk 10 ⟨734, 735, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_85 :
    ltS24_boxOk 10 ⟨735, 736, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_86 :
    ltS24_boxOk 10 ⟨736, 737, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_87 :
    ltS24_boxOk 10 ⟨737, 738, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_88 :
    ltS24_boxOk 10 ⟨738, 739, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_89 :
    ltS24_boxOk 10 ⟨739, 740, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_90 :
    ltS24_boxOk 10 ⟨740, 741, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_91 :
    ltS24_boxOk 10 ⟨741, 742, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_92 :
    ltS24_boxOk 10 ⟨742, 743, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_93 :
    ltS24_boxOk 10 ⟨743, 744, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_94 :
    ltS24_boxOk 10 ⟨744, 745, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_95 :
    ltS24_boxOk 10 ⟨745, 746, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_96 :
    ltS24_boxOk 10 ⟨746, 747, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_97 :
    ltS24_boxOk 10 ⟨747, 748, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_98 :
    ltS24_boxOk 10 ⟨748, 749, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_99 :
    ltS24_boxOk 10 ⟨749, 750, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_100 :
    ltS24_boxOk 10 ⟨750, 751, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_101 :
    ltS24_boxOk 10 ⟨751, 752, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_102 :
    ltS24_boxOk 10 ⟨752, 753, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_103 :
    ltS24_boxOk 10 ⟨753, 754, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_104 :
    ltS24_boxOk 10 ⟨754, 755, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_105 :
    ltS24_boxOk 10 ⟨755, 756, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_106 :
    ltS24_boxOk 10 ⟨756, 757, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_107 :
    ltS24_boxOk 10 ⟨757, 758, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_108 :
    ltS24_boxOk 10 ⟨758, 759, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_109 :
    ltS24_boxOk 10 ⟨759, 760, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_110 :
    ltS24_boxOk 10 ⟨760, 761, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_111 :
    ltS24_boxOk 10 ⟨761, 762, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_112 :
    ltS24_boxOk 10 ⟨762, 763, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_113 :
    ltS24_boxOk 10 ⟨763, 764, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_114 :
    ltS24_boxOk 10 ⟨764, 765, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_115 :
    ltS24_boxOk 10 ⟨765, 766, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_116 :
    ltS24_boxOk 10 ⟨766, 767, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_117 :
    ltS24_boxOk 10 ⟨767, 768, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_118 :
    ltS24_boxOk 10 ⟨768, 769, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_119 :
    ltS24_boxOk 10 ⟨769, 770, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_120 :
    ltS24_boxOk 10 ⟨770, 771, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_121 :
    ltS24_boxOk 10 ⟨771, 772, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_122 :
    ltS24_boxOk 10 ⟨772, 773, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_123 :
    ltS24_boxOk 10 ⟨773, 774, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_124 :
    ltS24_boxOk 10 ⟨774, 775, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_125 :
    ltS24_boxOk 10 ⟨775, 776, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_126 :
    ltS24_boxOk 10 ⟨776, 777, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_127 :
    ltS24_boxOk 10 ⟨777, 778, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_128 :
    ltS24_boxOk 10 ⟨778, 779, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_129 :
    ltS24_boxOk 10 ⟨779, 780, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_130 :
    ltS24_boxOk 10 ⟨780, 781, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_131 :
    ltS24_boxOk 10 ⟨781, 782, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_132 :
    ltS24_boxOk 10 ⟨782, 783, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_133 :
    ltS24_boxOk 10 ⟨783, 784, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_134 :
    ltS24_boxOk 10 ⟨784, 785, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_135 :
    ltS24_boxOk 10 ⟨785, 786, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_136 :
    ltS24_boxOk 10 ⟨786, 787, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_137 :
    ltS24_boxOk 10 ⟨787, 788, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_138 :
    ltS24_boxOk 10 ⟨788, 789, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_139 :
    ltS24_boxOk 10 ⟨789, 790, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_140 :
    ltS24_boxOk 10 ⟨790, 791, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_141 :
    ltS24_boxOk 10 ⟨791, 792, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_142 :
    ltS24_boxOk 10 ⟨792, 793, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_143 :
    ltS24_boxOk 10 ⟨793, 794, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_144 :
    ltS24_boxOk 10 ⟨794, 795, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_145 :
    ltS24_boxOk 10 ⟨795, 796, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_146 :
    ltS24_boxOk 10 ⟨796, 797, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_147 :
    ltS24_boxOk 10 ⟨797, 798, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_148 :
    ltS24_boxOk 10 ⟨798, 799, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_149 :
    ltS24_boxOk 10 ⟨799, 800, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_150 :
    ltS24_boxOk 10 ⟨800, 801, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_151 :
    ltS24_boxOk 10 ⟨801, 802, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_152 :
    ltS24_boxOk 10 ⟨802, 803, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_153 :
    ltS24_boxOk 10 ⟨803, 804, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_154 :
    ltS24_boxOk 10 ⟨804, 805, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_155 :
    ltS24_boxOk 10 ⟨805, 806, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_156 :
    ltS24_boxOk 10 ⟨806, 807, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_157 :
    ltS24_boxOk 10 ⟨807, 808, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_158 :
    ltS24_boxOk 10 ⟨808, 809, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_159 :
    ltS24_boxOk 10 ⟨809, 810, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_160 :
    ltS24_boxOk 10 ⟨810, 811, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_161 :
    ltS24_boxOk 10 ⟨811, 813, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_162 :
    ltS24_boxOk 10 ⟨813, 815, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_163 :
    ltS24_boxOk 10 ⟨815, 817, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_164 :
    ltS24_boxOk 10 ⟨817, 819, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_165 :
    ltS24_boxOk 10 ⟨819, 821, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_166 :
    ltS24_boxOk 10 ⟨821, 823, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_167 :
    ltS24_boxOk 10 ⟨823, 825, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_168 :
    ltS24_boxOk 10 ⟨825, 827, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_169 :
    ltS24_boxOk 10 ⟨827, 829, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_170 :
    ltS24_boxOk 10 ⟨829, 831, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_171 :
    ltS24_boxOk 10 ⟨831, 833, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_172 :
    ltS24_boxOk 10 ⟨833, 835, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_173 :
    ltS24_boxOk 10 ⟨835, 837, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_174 :
    ltS24_boxOk 10 ⟨837, 839, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_175 :
    ltS24_boxOk 10 ⟨839, 841, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_176 :
    ltS24_boxOk 10 ⟨841, 843, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_177 :
    ltS24_boxOk 10 ⟨843, 845, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_178 :
    ltS24_boxOk 10 ⟨845, 847, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_179 :
    ltS24_boxOk 10 ⟨847, 849, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_180 :
    ltS24_boxOk 10 ⟨849, 851, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_181 :
    ltS24_boxOk 10 ⟨851, 853, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_182 :
    ltS24_boxOk 10 ⟨853, 855, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_183 :
    ltS24_boxOk 10 ⟨855, 857, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_184 :
    ltS24_boxOk 10 ⟨857, 859, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_185 :
    ltS24_boxOk 10 ⟨859, 861, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_186 :
    ltS24_boxOk 10 ⟨861, 863, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_187 :
    ltS24_boxOk 10 ⟨863, 865, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_188 :
    ltS24_boxOk 10 ⟨865, 867, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_189 :
    ltS24_boxOk 10 ⟨867, 869, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_190 :
    ltS24_boxOk 10 ⟨869, 871, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_191 :
    ltS24_boxOk 10 ⟨871, 873, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_192 :
    ltS24_boxOk 10 ⟨873, 875, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_193 :
    ltS24_boxOk 10 ⟨875, 877, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_194 :
    ltS24_boxOk 10 ⟨877, 879, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_195 :
    ltS24_boxOk 10 ⟨879, 881, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_196 :
    ltS24_boxOk 10 ⟨881, 883, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_197 :
    ltS24_boxOk 10 ⟨883, 885, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_198 :
    ltS24_boxOk 10 ⟨885, 887, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_199 :
    ltS24_boxOk 10 ⟨887, 889, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_200 :
    ltS24_boxOk 10 ⟨889, 893, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_201 :
    ltS24_boxOk 10 ⟨893, 897, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_202 :
    ltS24_boxOk 10 ⟨897, 901, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_203 :
    ltS24_boxOk 10 ⟨901, 905, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_204 :
    ltS24_boxOk 10 ⟨905, 909, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_205 :
    ltS24_boxOk 10 ⟨909, 913, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_206 :
    ltS24_boxOk 10 ⟨913, 917, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_207 :
    ltS24_boxOk 10 ⟨917, 921, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_208 :
    ltS24_boxOk 10 ⟨921, 925, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_209 :
    ltS24_boxOk 10 ⟨925, 929, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_210 :
    ltS24_boxOk 10 ⟨929, 933, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_211 :
    ltS24_boxOk 10 ⟨933, 937, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_212 :
    ltS24_boxOk 10 ⟨937, 941, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_213 :
    ltS24_boxOk 10 ⟨941, 945, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_214 :
    ltS24_boxOk 10 ⟨945, 949, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_215 :
    ltS24_boxOk 10 ⟨949, 953, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_216 :
    ltS24_boxOk 10 ⟨953, 957, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_217 :
    ltS24_boxOk 10 ⟨957, 961, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_218 :
    ltS24_boxOk 10 ⟨961, 965, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_219 :
    ltS24_boxOk 10 ⟨965, 969, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_220 :
    ltS24_boxOk 10 ⟨969, 973, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_221 :
    ltS24_boxOk 10 ⟨973, 977, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_222 :
    ltS24_boxOk 10 ⟨977, 981, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_223 :
    ltS24_boxOk 10 ⟨981, 985, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_224 :
    ltS24_boxOk 10 ⟨985, 989, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_225 :
    ltS24_boxOk 10 ⟨989, 993, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_226 :
    ltS24_boxOk 10 ⟨993, 997, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_227 :
    ltS24_boxOk 10 ⟨997, 1001, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_228 :
    ltS24_boxOk 10 ⟨1001, 1005, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_229 :
    ltS24_boxOk 10 ⟨1005, 1009, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_230 :
    ltS24_boxOk 10 ⟨1009, 1013, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_231 :
    ltS24_boxOk 10 ⟨1013, 1017, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_232 :
    ltS24_boxOk 10 ⟨1017, 1025, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_233 :
    ltS24_boxOk 10 ⟨1025, 1033, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_234 :
    ltS24_boxOk 10 ⟨1033, 1041, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_235 :
    ltS24_boxOk 10 ⟨1041, 1049, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_236 :
    ltS24_boxOk 10 ⟨1049, 1057, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_237 :
    ltS24_boxOk 10 ⟨1057, 1065, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_238 :
    ltS24_boxOk 10 ⟨1065, 1073, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_239 :
    ltS24_boxOk 10 ⟨1073, 1081, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_240 :
    ltS24_boxOk 10 ⟨1081, 1089, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_241 :
    ltS24_boxOk 10 ⟨1089, 1097, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_242 :
    ltS24_boxOk 10 ⟨1097, 1105, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_243 :
    ltS24_boxOk 10 ⟨1105, 1113, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_244 :
    ltS24_boxOk 10 ⟨1113, 1121, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_245 :
    ltS24_boxOk 10 ⟨1121, 1129, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_246 :
    ltS24_boxOk 10 ⟨1129, 1137, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_247 :
    ltS24_boxOk 10 ⟨1137, 1145, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_248 :
    ltS24_boxOk 10 ⟨1145, 1153, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_249 :
    ltS24_boxOk 10 ⟨1153, 1161, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_250 :
    ltS24_boxOk 10 ⟨1161, 1169, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_251 :
    ltS24_boxOk 10 ⟨1169, 1177, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_252 :
    ltS24_boxOk 10 ⟨1177, 1185, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_253 :
    ltS24_boxOk 10 ⟨1185, 1193, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_254 :
    ltS24_boxOk 10 ⟨1193, 1201, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_255 :
    ltS24_boxOk 10 ⟨1201, 1209, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_256 :
    ltS24_boxOk 10 ⟨1209, 1217, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_257 :
    ltS24_boxOk 10 ⟨1217, 1225, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_258 :
    ltS24_boxOk 10 ⟨1225, 1233, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_259 :
    ltS24_boxOk 10 ⟨1233, 1241, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_260 :
    ltS24_boxOk 10 ⟨1241, 1257, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_261 :
    ltS24_boxOk 10 ⟨1257, 1273, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_262 :
    ltS24_boxOk 10 ⟨1273, 1289, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_263 :
    ltS24_boxOk 10 ⟨1289, 1305, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_264 :
    ltS24_boxOk 10 ⟨1305, 1321, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_265 :
    ltS24_boxOk 10 ⟨1321, 1337, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_266 :
    ltS24_boxOk 10 ⟨1337, 1353, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_267 :
    ltS24_boxOk 10 ⟨1353, 1369, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_268 :
    ltS24_boxOk 10 ⟨1369, 1385, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_269 :
    ltS24_boxOk 10 ⟨1385, 1401, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_270 :
    ltS24_boxOk 10 ⟨1401, 1417, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_271 :
    ltS24_boxOk 10 ⟨1417, 1433, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_272 :
    ltS24_boxOk 10 ⟨1433, 1449, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_273 :
    ltS24_boxOk 10 ⟨1449, 1465, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_274 :
    ltS24_boxOk 10 ⟨1465, 1481, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_275 :
    ltS24_boxOk 10 ⟨1481, 1497, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_276 :
    ltS24_boxOk 10 ⟨1497, 1513, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_277 :
    ltS24_boxOk 10 ⟨1513, 1529, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_278 :
    ltS24_boxOk 10 ⟨1529, 1545, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_279 :
    ltS24_boxOk 10 ⟨1545, 1561, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_280 :
    ltS24_boxOk 10 ⟨1561, 1577, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_281 :
    ltS24_boxOk 10 ⟨1577, 1593, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_282 :
    ltS24_boxOk 10 ⟨1593, 1609, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_283 :
    ltS24_boxOk 10 ⟨1609, 1625, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_284 :
    ltS24_boxOk 10 ⟨1625, 1657, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_285 :
    ltS24_boxOk 10 ⟨1657, 1689, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_286 :
    ltS24_boxOk 10 ⟨1689, 1721, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_287 :
    ltS24_boxOk 10 ⟨1721, 1753, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_288 :
    ltS24_boxOk 10 ⟨1753, 1785, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_289 :
    ltS24_boxOk 10 ⟨1785, 1817, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_290 :
    ltS24_boxOk 10 ⟨1817, 1849, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_291 :
    ltS24_boxOk 10 ⟨1849, 1881, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_292 :
    ltS24_boxOk 10 ⟨1881, 1913, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_293 :
    ltS24_boxOk 10 ⟨1913, 1945, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_294 :
    ltS24_boxOk 10 ⟨1945, 1977, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_295 :
    ltS24_boxOk 10 ⟨1977, 2009, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_296 :
    ltS24_boxOk 10 ⟨2009, 2041, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_297 :
    ltS24_boxOk 10 ⟨2041, 2073, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_298 :
    ltS24_boxOk 10 ⟨2073, 2105, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_299 :
    ltS24_boxOk 10 ⟨2105, 2137, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_300 :
    ltS24_boxOk 10 ⟨2137, 2169, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_301 :
    ltS24_boxOk 10 ⟨2169, 2201, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_302 :
    ltS24_boxOk 10 ⟨2201, 2233, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_303 :
    ltS24_boxOk 10 ⟨2233, 2265, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_304 :
    ltS24_boxOk 10 ⟨2265, 2297, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_305 :
    ltS24_boxOk 10 ⟨2297, 2361, 64, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_306 :
    ltS24_boxOk 10 ⟨2361, 2425, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_307 :
    ltS24_boxOk 10 ⟨2425, 2489, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_308 :
    ltS24_boxOk 10 ⟨2489, 2553, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_309 :
    ltS24_boxOk 10 ⟨2553, 2617, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_310 :
    ltS24_boxOk 10 ⟨2617, 2681, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_311 :
    ltS24_boxOk 10 ⟨2681, 2745, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_312 :
    ltS24_boxOk 10 ⟨2745, 2809, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_313 :
    ltS24_boxOk 10 ⟨2809, 2873, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_314 :
    ltS24_boxOk 10 ⟨2873, 2937, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_315 :
    ltS24_boxOk 10 ⟨2937, 3001, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_316 :
    ltS24_boxOk 10 ⟨3001, 3065, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_317 :
    ltS24_boxOk 10 ⟨3065, 3129, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_318 :
    ltS24_boxOk 10 ⟨3129, 3193, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_319 :
    ltS24_boxOk 10 ⟨3193, 3257, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_320 :
    ltS24_boxOk 10 ⟨3257, 3321, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_321 :
    ltS24_boxOk 10 ⟨3321, 3385, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_322 :
    ltS24_boxOk 10 ⟨3385, 3449, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_323 :
    ltS24_boxOk 10 ⟨3449, 3513, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_324 :
    ltS24_boxOk 10 ⟨3513, 3577, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_325 :
    ltS24_boxOk 10 ⟨3577, 3705, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_326 :
    ltS24_boxOk 10 ⟨3705, 3840, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      10 60 1
      1438 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      10 60 1
      11 1 (ltS24_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_59 <|
  hr
private theorem ltS24_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      10 60 1
      770 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      10 60 1
      1438 128 (ltS24_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_119 <|
  hr
private theorem ltS24_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      10 60 1
      849 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      10 60 1
      770 64 (ltS24_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_179 <|
  hr
private theorem ltS24_sp10_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      10 60 1
      1081 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      10 60 1
      849 64 (ltS24_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_239 <|
  hr
private theorem ltS24_sp10_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      10 60 1
      2137 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      10 60 1
      1081 64 (ltS24_sp10_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_299 <|
  hr
private theorem ltS24_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      10 60 1
      2137 64 ltS24_sp10_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp10_326 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS24_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      10 60 1
      11 1 ltS24_sp10_boxes = true :=
  ltS24_sp10_ok_s0 <|
  ltS24_sp10_ok_s1 <|
  ltS24_sp10_ok_s2 <|
  ltS24_sp10_ok_s3 <|
  ltS24_sp10_ok_s4 <|
  ltS24_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
