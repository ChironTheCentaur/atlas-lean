/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1bbCore

/-!
# Single-Correlator Spinning Continuum Chunk 4 for `[0.518225, 0.5184] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `top_1bb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1bb_sp10_0 :
    top_1bb_boxOk 10 ⟨1408, 1409, 128, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_1 :
    top_1bb_boxOk 10 ⟨2818, 2819, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_2 :
    top_1bb_boxOk 10 ⟨2819, 2820, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_3 :
    top_1bb_boxOk 10 ⟨2820, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_4 :
    top_1bb_boxOk 10 ⟨2821, 2822, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_5 :
    top_1bb_boxOk 10 ⟨2822, 2823, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_6 :
    top_1bb_boxOk 10 ⟨2823, 2824, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_7 :
    top_1bb_boxOk 10 ⟨2824, 2825, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_8 :
    top_1bb_boxOk 10 ⟨2825, 2826, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_9 :
    top_1bb_boxOk 10 ⟨2826, 2827, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_10 :
    top_1bb_boxOk 10 ⟨2827, 2828, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_11 :
    top_1bb_boxOk 10 ⟨2828, 2829, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_12 :
    top_1bb_boxOk 10 ⟨2829, 2830, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_13 :
    top_1bb_boxOk 10 ⟨2830, 2831, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_14 :
    top_1bb_boxOk 10 ⟨2831, 2832, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_15 :
    top_1bb_boxOk 10 ⟨2832, 2833, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_16 :
    top_1bb_boxOk 10 ⟨2833, 2834, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_17 :
    top_1bb_boxOk 10 ⟨2834, 2835, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_18 :
    top_1bb_boxOk 10 ⟨2835, 2836, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_19 :
    top_1bb_boxOk 10 ⟨2836, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_20 :
    top_1bb_boxOk 10 ⟨2837, 2838, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_21 :
    top_1bb_boxOk 10 ⟨2838, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_22 :
    top_1bb_boxOk 10 ⟨2839, 2840, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_23 :
    top_1bb_boxOk 10 ⟨1420, 1421, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_24 :
    top_1bb_boxOk 10 ⟨1421, 1422, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_25 :
    top_1bb_boxOk 10 ⟨1422, 1423, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_26 :
    top_1bb_boxOk 10 ⟨1423, 1424, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_27 :
    top_1bb_boxOk 10 ⟨1424, 1425, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_28 :
    top_1bb_boxOk 10 ⟨1425, 1426, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_29 :
    top_1bb_boxOk 10 ⟨1426, 1427, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_30 :
    top_1bb_boxOk 10 ⟨1427, 1428, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_31 :
    top_1bb_boxOk 10 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_32 :
    top_1bb_boxOk 10 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_33 :
    top_1bb_boxOk 10 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_34 :
    top_1bb_boxOk 10 ⟨1431, 1432, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_35 :
    top_1bb_boxOk 10 ⟨1432, 1433, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_36 :
    top_1bb_boxOk 10 ⟨1433, 1434, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_37 :
    top_1bb_boxOk 10 ⟨717, 718, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_38 :
    top_1bb_boxOk 10 ⟨718, 719, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_39 :
    top_1bb_boxOk 10 ⟨719, 720, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_40 :
    top_1bb_boxOk 10 ⟨720, 721, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_41 :
    top_1bb_boxOk 10 ⟨721, 722, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_42 :
    top_1bb_boxOk 10 ⟨722, 723, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_43 :
    top_1bb_boxOk 10 ⟨723, 724, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_44 :
    top_1bb_boxOk 10 ⟨724, 725, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_45 :
    top_1bb_boxOk 10 ⟨725, 726, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_46 :
    top_1bb_boxOk 10 ⟨726, 727, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_47 :
    top_1bb_boxOk 10 ⟨727, 728, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_48 :
    top_1bb_boxOk 10 ⟨728, 729, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_49 :
    top_1bb_boxOk 10 ⟨729, 730, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_50 :
    top_1bb_boxOk 10 ⟨730, 731, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_51 :
    top_1bb_boxOk 10 ⟨731, 732, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_52 :
    top_1bb_boxOk 10 ⟨732, 733, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_53 :
    top_1bb_boxOk 10 ⟨733, 734, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_54 :
    top_1bb_boxOk 10 ⟨734, 735, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_55 :
    top_1bb_boxOk 10 ⟨735, 736, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_56 :
    top_1bb_boxOk 10 ⟨736, 737, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_57 :
    top_1bb_boxOk 10 ⟨737, 738, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_58 :
    top_1bb_boxOk 10 ⟨738, 739, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_59 :
    top_1bb_boxOk 10 ⟨739, 740, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_60 :
    top_1bb_boxOk 10 ⟨740, 741, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_61 :
    top_1bb_boxOk 10 ⟨741, 742, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_62 :
    top_1bb_boxOk 10 ⟨742, 743, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_63 :
    top_1bb_boxOk 10 ⟨743, 744, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_64 :
    top_1bb_boxOk 10 ⟨744, 745, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_65 :
    top_1bb_boxOk 10 ⟨745, 746, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_66 :
    top_1bb_boxOk 10 ⟨746, 747, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_67 :
    top_1bb_boxOk 10 ⟨747, 748, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_68 :
    top_1bb_boxOk 10 ⟨748, 749, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_69 :
    top_1bb_boxOk 10 ⟨749, 750, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_70 :
    top_1bb_boxOk 10 ⟨750, 751, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_71 :
    top_1bb_boxOk 10 ⟨751, 752, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_72 :
    top_1bb_boxOk 10 ⟨752, 753, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_73 :
    top_1bb_boxOk 10 ⟨753, 754, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_74 :
    top_1bb_boxOk 10 ⟨754, 755, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_75 :
    top_1bb_boxOk 10 ⟨755, 756, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_76 :
    top_1bb_boxOk 10 ⟨756, 757, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_77 :
    top_1bb_boxOk 10 ⟨757, 758, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_78 :
    top_1bb_boxOk 10 ⟨758, 759, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_79 :
    top_1bb_boxOk 10 ⟨759, 760, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_80 :
    top_1bb_boxOk 10 ⟨760, 761, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_81 :
    top_1bb_boxOk 10 ⟨761, 762, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_82 :
    top_1bb_boxOk 10 ⟨762, 763, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_83 :
    top_1bb_boxOk 10 ⟨763, 764, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_84 :
    top_1bb_boxOk 10 ⟨764, 765, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_85 :
    top_1bb_boxOk 10 ⟨765, 766, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_86 :
    top_1bb_boxOk 10 ⟨766, 767, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_87 :
    top_1bb_boxOk 10 ⟨767, 768, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_88 :
    top_1bb_boxOk 10 ⟨768, 769, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_89 :
    top_1bb_boxOk 10 ⟨769, 770, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_90 :
    top_1bb_boxOk 10 ⟨770, 771, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_91 :
    top_1bb_boxOk 10 ⟨771, 772, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_92 :
    top_1bb_boxOk 10 ⟨772, 773, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_93 :
    top_1bb_boxOk 10 ⟨773, 774, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_94 :
    top_1bb_boxOk 10 ⟨774, 775, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_95 :
    top_1bb_boxOk 10 ⟨775, 776, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_96 :
    top_1bb_boxOk 10 ⟨776, 777, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_97 :
    top_1bb_boxOk 10 ⟨777, 778, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_98 :
    top_1bb_boxOk 10 ⟨778, 779, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_99 :
    top_1bb_boxOk 10 ⟨779, 780, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_100 :
    top_1bb_boxOk 10 ⟨780, 781, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_101 :
    top_1bb_boxOk 10 ⟨781, 782, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_102 :
    top_1bb_boxOk 10 ⟨782, 783, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_103 :
    top_1bb_boxOk 10 ⟨783, 784, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_104 :
    top_1bb_boxOk 10 ⟨784, 785, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_105 :
    top_1bb_boxOk 10 ⟨785, 786, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_106 :
    top_1bb_boxOk 10 ⟨786, 787, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_107 :
    top_1bb_boxOk 10 ⟨787, 788, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_108 :
    top_1bb_boxOk 10 ⟨788, 789, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_109 :
    top_1bb_boxOk 10 ⟨789, 790, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_110 :
    top_1bb_boxOk 10 ⟨790, 791, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_111 :
    top_1bb_boxOk 10 ⟨791, 792, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_112 :
    top_1bb_boxOk 10 ⟨792, 793, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_113 :
    top_1bb_boxOk 10 ⟨793, 794, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_114 :
    top_1bb_boxOk 10 ⟨794, 795, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_115 :
    top_1bb_boxOk 10 ⟨795, 796, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_116 :
    top_1bb_boxOk 10 ⟨796, 797, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_117 :
    top_1bb_boxOk 10 ⟨797, 798, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_118 :
    top_1bb_boxOk 10 ⟨798, 799, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_119 :
    top_1bb_boxOk 10 ⟨799, 800, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_120 :
    top_1bb_boxOk 10 ⟨800, 801, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_121 :
    top_1bb_boxOk 10 ⟨801, 802, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_122 :
    top_1bb_boxOk 10 ⟨802, 803, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_123 :
    top_1bb_boxOk 10 ⟨803, 804, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_124 :
    top_1bb_boxOk 10 ⟨804, 805, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_125 :
    top_1bb_boxOk 10 ⟨805, 806, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_126 :
    top_1bb_boxOk 10 ⟨403, 404, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_127 :
    top_1bb_boxOk 10 ⟨404, 405, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_128 :
    top_1bb_boxOk 10 ⟨405, 406, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_129 :
    top_1bb_boxOk 10 ⟨406, 407, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_130 :
    top_1bb_boxOk 10 ⟨407, 408, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_131 :
    top_1bb_boxOk 10 ⟨408, 409, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_132 :
    top_1bb_boxOk 10 ⟨409, 410, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_133 :
    top_1bb_boxOk 10 ⟨410, 411, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_134 :
    top_1bb_boxOk 10 ⟨411, 412, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_135 :
    top_1bb_boxOk 10 ⟨412, 413, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_136 :
    top_1bb_boxOk 10 ⟨413, 414, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_137 :
    top_1bb_boxOk 10 ⟨414, 415, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_138 :
    top_1bb_boxOk 10 ⟨415, 416, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_139 :
    top_1bb_boxOk 10 ⟨416, 417, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_140 :
    top_1bb_boxOk 10 ⟨417, 418, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_141 :
    top_1bb_boxOk 10 ⟨418, 419, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_142 :
    top_1bb_boxOk 10 ⟨419, 420, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_143 :
    top_1bb_boxOk 10 ⟨210, 211, 16, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_144 :
    top_1bb_boxOk 10 ⟨211, 212, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_145 :
    top_1bb_boxOk 10 ⟨212, 213, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_146 :
    top_1bb_boxOk 10 ⟨213, 214, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_147 :
    top_1bb_boxOk 10 ⟨214, 215, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_148 :
    top_1bb_boxOk 10 ⟨215, 216, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_149 :
    top_1bb_boxOk 10 ⟨216, 217, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_150 :
    top_1bb_boxOk 10 ⟨217, 218, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_151 :
    top_1bb_boxOk 10 ⟨218, 219, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_152 :
    top_1bb_boxOk 10 ⟨219, 220, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_153 :
    top_1bb_boxOk 10 ⟨220, 221, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_154 :
    top_1bb_boxOk 10 ⟨221, 222, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_155 :
    top_1bb_boxOk 10 ⟨222, 223, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_156 :
    top_1bb_boxOk 10 ⟨223, 224, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_157 :
    top_1bb_boxOk 10 ⟨224, 225, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_158 :
    top_1bb_boxOk 10 ⟨225, 227, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_159 :
    top_1bb_boxOk 10 ⟨227, 229, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_160 :
    top_1bb_boxOk 10 ⟨229, 231, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_161 :
    top_1bb_boxOk 10 ⟨231, 233, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_162 :
    top_1bb_boxOk 10 ⟨233, 235, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_163 :
    top_1bb_boxOk 10 ⟨235, 237, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_164 :
    top_1bb_boxOk 10 ⟨237, 239, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_165 :
    top_1bb_boxOk 10 ⟨239, 241, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_166 :
    top_1bb_boxOk 10 ⟨241, 243, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_167 :
    top_1bb_boxOk 10 ⟨243, 245, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_168 :
    top_1bb_boxOk 10 ⟨245, 247, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_169 :
    top_1bb_boxOk 10 ⟨247, 249, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_170 :
    top_1bb_boxOk 10 ⟨249, 251, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_171 :
    top_1bb_boxOk 10 ⟨251, 253, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_172 :
    top_1bb_boxOk 10 ⟨253, 257, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_173 :
    top_1bb_boxOk 10 ⟨257, 261, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_174 :
    top_1bb_boxOk 10 ⟨261, 265, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_175 :
    top_1bb_boxOk 10 ⟨265, 269, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_176 :
    top_1bb_boxOk 10 ⟨269, 273, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_177 :
    top_1bb_boxOk 10 ⟨273, 277, 16, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_178 :
    top_1bb_boxOk 10 ⟨277, 281, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_179 :
    top_1bb_boxOk 10 ⟨281, 285, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_180 :
    top_1bb_boxOk 10 ⟨285, 289, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_181 :
    top_1bb_boxOk 10 ⟨289, 293, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_182 :
    top_1bb_boxOk 10 ⟨293, 297, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_183 :
    top_1bb_boxOk 10 ⟨297, 301, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_184 :
    top_1bb_boxOk 10 ⟨301, 305, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_185 :
    top_1bb_boxOk 10 ⟨305, 313, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_186 :
    top_1bb_boxOk 10 ⟨313, 321, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_187 :
    top_1bb_boxOk 10 ⟨321, 329, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_188 :
    top_1bb_boxOk 10 ⟨329, 337, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_189 :
    top_1bb_boxOk 10 ⟨337, 345, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_190 :
    top_1bb_boxOk 10 ⟨345, 353, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_191 :
    top_1bb_boxOk 10 ⟨353, 361, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_192 :
    top_1bb_boxOk 10 ⟨361, 369, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_193 :
    top_1bb_boxOk 10 ⟨369, 377, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_194 :
    top_1bb_boxOk 10 ⟨377, 385, 16, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_195 :
    top_1bb_boxOk 10 ⟨385, 393, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_196 :
    top_1bb_boxOk 10 ⟨393, 401, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_197 :
    top_1bb_boxOk 10 ⟨401, 409, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_198 :
    top_1bb_boxOk 10 ⟨409, 425, 16, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_199 :
    top_1bb_boxOk 10 ⟨425, 441, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_200 :
    top_1bb_boxOk 10 ⟨441, 457, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_201 :
    top_1bb_boxOk 10 ⟨457, 473, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_202 :
    top_1bb_boxOk 10 ⟨473, 489, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_203 :
    top_1bb_boxOk 10 ⟨489, 505, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_204 :
    top_1bb_boxOk 10 ⟨505, 521, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_205 :
    top_1bb_boxOk 10 ⟨521, 537, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_206 :
    top_1bb_boxOk 10 ⟨537, 553, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_207 :
    top_1bb_boxOk 10 ⟨553, 569, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_208 :
    top_1bb_boxOk 10 ⟨569, 585, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_209 :
    top_1bb_boxOk 10 ⟨585, 601, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_210 :
    top_1bb_boxOk 10 ⟨601, 633, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_211 :
    top_1bb_boxOk 10 ⟨633, 665, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_212 :
    top_1bb_boxOk 10 ⟨665, 697, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_213 :
    top_1bb_boxOk 10 ⟨697, 729, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_214 :
    top_1bb_boxOk 10 ⟨729, 761, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_215 :
    top_1bb_boxOk 10 ⟨761, 793, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_216 :
    top_1bb_boxOk 10 ⟨793, 825, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_217 :
    top_1bb_boxOk 10 ⟨825, 857, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_218 :
    top_1bb_boxOk 10 ⟨857, 889, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_219 :
    top_1bb_boxOk 10 ⟨889, 921, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_220 :
    top_1bb_boxOk 10 ⟨921, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      10 60 1
      740 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      10 60 1
      11 1 (top_1bb_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_59 <|
  hr
private theorem top_1bb_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      10 60 1
      800 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      10 60 1
      740 64 (top_1bb_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_119 <|
  hr
private theorem top_1bb_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      10 60 1
      285 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      10 60 1
      800 64 (top_1bb_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_179 <|
  hr
private theorem top_1bb_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      10 60 1
      285 16 top_1bb_sp10_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp10_220 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_1bb_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      10 60 1
      11 1 top_1bb_sp10_boxes = true :=
  top_1bb_sp10_ok_s0 <|
  top_1bb_sp10_ok_s1 <|
  top_1bb_sp10_ok_s2 <|
  top_1bb_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
