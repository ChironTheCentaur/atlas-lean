/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbaCore

/-!
# Mixed Even Chunk 2 for `[0.5177,0.51805]x[1.37375,1.375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b4_10bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbba_ev4_0 :
    b4_10bbba_evBoxOk 4 ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_1 :
    b4_10bbba_evBoxOk 4 ⟨321, 322, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_2 :
    b4_10bbba_evBoxOk 4 ⟨161, 162, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_3 :
    b4_10bbba_evBoxOk 4 ⟨162, 163, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_4 :
    b4_10bbba_evBoxOk 4 ⟨163, 164, 32, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_5 :
    b4_10bbba_evBoxOk 4 ⟨328, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_6 :
    b4_10bbba_evBoxOk 4 ⟨329, 330, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_7 :
    b4_10bbba_evBoxOk 4 ⟨330, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_8 :
    b4_10bbba_evBoxOk 4 ⟨331, 332, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_9 :
    b4_10bbba_evBoxOk 4 ⟨332, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_10 :
    b4_10bbba_evBoxOk 4 ⟨333, 334, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_11 :
    b4_10bbba_evBoxOk 4 ⟨334, 335, 64, 22, 9, 2⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_12 :
    b4_10bbba_evBoxOk 4 ⟨670, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_13 :
    b4_10bbba_evBoxOk 4 ⟨671, 672, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_14 :
    b4_10bbba_evBoxOk 4 ⟨672, 673, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_15 :
    b4_10bbba_evBoxOk 4 ⟨673, 674, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_16 :
    b4_10bbba_evBoxOk 4 ⟨674, 675, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_17 :
    b4_10bbba_evBoxOk 4 ⟨675, 676, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_18 :
    b4_10bbba_evBoxOk 4 ⟨676, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_19 :
    b4_10bbba_evBoxOk 4 ⟨677, 678, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_20 :
    b4_10bbba_evBoxOk 4 ⟨678, 679, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_21 :
    b4_10bbba_evBoxOk 4 ⟨679, 680, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_22 :
    b4_10bbba_evBoxOk 4 ⟨680, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_23 :
    b4_10bbba_evBoxOk 4 ⟨681, 682, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_24 :
    b4_10bbba_evBoxOk 4 ⟨682, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_25 :
    b4_10bbba_evBoxOk 4 ⟨683, 684, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_26 :
    b4_10bbba_evBoxOk 4 ⟨684, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_27 :
    b4_10bbba_evBoxOk 4 ⟨685, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_28 :
    b4_10bbba_evBoxOk 4 ⟨687, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_29 :
    b4_10bbba_evBoxOk 4 ⟨689, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_30 :
    b4_10bbba_evBoxOk 4 ⟨691, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_31 :
    b4_10bbba_evBoxOk 4 ⟨693, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_32 :
    b4_10bbba_evBoxOk 4 ⟨695, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_33 :
    b4_10bbba_evBoxOk 4 ⟨697, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_34 :
    b4_10bbba_evBoxOk 4 ⟨699, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_35 :
    b4_10bbba_evBoxOk 4 ⟨701, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_36 :
    b4_10bbba_evBoxOk 4 ⟨703, 705, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_37 :
    b4_10bbba_evBoxOk 4 ⟨705, 709, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_38 :
    b4_10bbba_evBoxOk 4 ⟨709, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_39 :
    b4_10bbba_evBoxOk 4 ⟨713, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_40 :
    b4_10bbba_evBoxOk 4 ⟨717, 721, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_41 :
    b4_10bbba_evBoxOk 4 ⟨721, 725, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_42 :
    b4_10bbba_evBoxOk 4 ⟨725, 729, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_43 :
    b4_10bbba_evBoxOk 4 ⟨729, 733, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_44 :
    b4_10bbba_evBoxOk 4 ⟨733, 737, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_45 :
    b4_10bbba_evBoxOk 4 ⟨737, 741, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_46 :
    b4_10bbba_evBoxOk 4 ⟨741, 745, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_47 :
    b4_10bbba_evBoxOk 4 ⟨745, 749, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_48 :
    b4_10bbba_evBoxOk 4 ⟨749, 753, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_49 :
    b4_10bbba_evBoxOk 4 ⟨753, 757, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_50 :
    b4_10bbba_evBoxOk 4 ⟨757, 761, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_51 :
    b4_10bbba_evBoxOk 4 ⟨761, 765, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_52 :
    b4_10bbba_evBoxOk 4 ⟨765, 769, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_53 :
    b4_10bbba_evBoxOk 4 ⟨769, 773, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_54 :
    b4_10bbba_evBoxOk 4 ⟨773, 777, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_55 :
    b4_10bbba_evBoxOk 4 ⟨777, 781, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_56 :
    b4_10bbba_evBoxOk 4 ⟨781, 785, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_57 :
    b4_10bbba_evBoxOk 4 ⟨785, 789, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_58 :
    b4_10bbba_evBoxOk 4 ⟨789, 793, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_59 :
    b4_10bbba_evBoxOk 4 ⟨793, 797, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_60 :
    b4_10bbba_evBoxOk 4 ⟨797, 799, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_61 :
    b4_10bbba_evBoxOk 4 ⟨799, 801, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_62 :
    b4_10bbba_evBoxOk 4 ⟨801, 803, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_63 :
    b4_10bbba_evBoxOk 4 ⟨803, 805, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_64 :
    b4_10bbba_evBoxOk 4 ⟨805, 807, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_65 :
    b4_10bbba_evBoxOk 4 ⟨807, 809, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_66 :
    b4_10bbba_evBoxOk 4 ⟨809, 811, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_67 :
    b4_10bbba_evBoxOk 4 ⟨811, 813, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_68 :
    b4_10bbba_evBoxOk 4 ⟨813, 815, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_69 :
    b4_10bbba_evBoxOk 4 ⟨815, 817, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_70 :
    b4_10bbba_evBoxOk 4 ⟨817, 819, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_71 :
    b4_10bbba_evBoxOk 4 ⟨819, 821, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_72 :
    b4_10bbba_evBoxOk 4 ⟨821, 823, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_73 :
    b4_10bbba_evBoxOk 4 ⟨823, 825, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_74 :
    b4_10bbba_evBoxOk 4 ⟨825, 827, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_75 :
    b4_10bbba_evBoxOk 4 ⟨827, 829, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_76 :
    b4_10bbba_evBoxOk 4 ⟨829, 831, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_77 :
    b4_10bbba_evBoxOk 4 ⟨831, 833, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_78 :
    b4_10bbba_evBoxOk 4 ⟨833, 835, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_79 :
    b4_10bbba_evBoxOk 4 ⟨835, 837, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_80 :
    b4_10bbba_evBoxOk 4 ⟨837, 839, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_81 :
    b4_10bbba_evBoxOk 4 ⟨839, 841, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_82 :
    b4_10bbba_evBoxOk 4 ⟨841, 843, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_83 :
    b4_10bbba_evBoxOk 4 ⟨843, 845, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_84 :
    b4_10bbba_evBoxOk 4 ⟨845, 846, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_85 :
    b4_10bbba_evBoxOk 4 ⟨846, 847, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_86 :
    b4_10bbba_evBoxOk 4 ⟨847, 848, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_87 :
    b4_10bbba_evBoxOk 4 ⟨848, 849, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_88 :
    b4_10bbba_evBoxOk 4 ⟨849, 850, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_89 :
    b4_10bbba_evBoxOk 4 ⟨850, 851, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_90 :
    b4_10bbba_evBoxOk 4 ⟨851, 852, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_91 :
    b4_10bbba_evBoxOk 4 ⟨852, 853, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_92 :
    b4_10bbba_evBoxOk 4 ⟨853, 854, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_93 :
    b4_10bbba_evBoxOk 4 ⟨854, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_94 :
    b4_10bbba_evBoxOk 4 ⟨855, 856, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_95 :
    b4_10bbba_evBoxOk 4 ⟨856, 857, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_96 :
    b4_10bbba_evBoxOk 4 ⟨857, 858, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_97 :
    b4_10bbba_evBoxOk 4 ⟨858, 859, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_98 :
    b4_10bbba_evBoxOk 4 ⟨859, 860, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_99 :
    b4_10bbba_evBoxOk 4 ⟨860, 861, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_100 :
    b4_10bbba_evBoxOk 4 ⟨861, 862, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_101 :
    b4_10bbba_evBoxOk 4 ⟨862, 863, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_102 :
    b4_10bbba_evBoxOk 4 ⟨863, 864, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_103 :
    b4_10bbba_evBoxOk 4 ⟨864, 865, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_104 :
    b4_10bbba_evBoxOk 4 ⟨865, 866, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_105 :
    b4_10bbba_evBoxOk 4 ⟨866, 867, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_106 :
    b4_10bbba_evBoxOk 4 ⟨867, 868, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_107 :
    b4_10bbba_evBoxOk 4 ⟨868, 869, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_108 :
    b4_10bbba_evBoxOk 4 ⟨869, 870, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_109 :
    b4_10bbba_evBoxOk 4 ⟨870, 871, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_110 :
    b4_10bbba_evBoxOk 4 ⟨871, 872, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_111 :
    b4_10bbba_evBoxOk 4 ⟨872, 873, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_112 :
    b4_10bbba_evBoxOk 4 ⟨873, 874, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_113 :
    b4_10bbba_evBoxOk 4 ⟨874, 875, 128, 21, 9, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_114 :
    b4_10bbba_evBoxOk 4 ⟨875, 876, 128, 21, 8, 2⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_115 :
    b4_10bbba_evBoxOk 4 ⟨876, 877, 128, 21, 8, 2⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_116 :
    b4_10bbba_evBoxOk 4 ⟨877, 878, 128, 21, 11, 2⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_117 :
    b4_10bbba_evBoxOk 4 ⟨1756, 1757, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_118 :
    b4_10bbba_evBoxOk 4 ⟨1757, 1758, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_119 :
    b4_10bbba_evBoxOk 4 ⟨1758, 1759, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_120 :
    b4_10bbba_evBoxOk 4 ⟨1759, 1760, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_121 :
    b4_10bbba_evBoxOk 4 ⟨1760, 1761, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_122 :
    b4_10bbba_evBoxOk 4 ⟨1761, 1763, 256, 21, 9, 2⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_123 :
    b4_10bbba_evBoxOk 4 ⟨1763, 1765, 256, 21, 8, 2⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_124 :
    b4_10bbba_evBoxOk 4 ⟨1765, 1767, 256, 21, 8, 2⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_125 :
    b4_10bbba_evBoxOk 4 ⟨1767, 1769, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_126 :
    b4_10bbba_evBoxOk 4 ⟨1769, 1771, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_127 :
    b4_10bbba_evBoxOk 4 ⟨1771, 1773, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_128 :
    b4_10bbba_evBoxOk 4 ⟨1773, 1775, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_129 :
    b4_10bbba_evBoxOk 4 ⟨1775, 1777, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_130 :
    b4_10bbba_evBoxOk 4 ⟨1777, 1779, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_131 :
    b4_10bbba_evBoxOk 4 ⟨1779, 1781, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_132 :
    b4_10bbba_evBoxOk 4 ⟨1781, 1783, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_133 :
    b4_10bbba_evBoxOk 4 ⟨1783, 1785, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_134 :
    b4_10bbba_evBoxOk 4 ⟨1785, 1787, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_135 :
    b4_10bbba_evBoxOk 4 ⟨1787, 1789, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_136 :
    b4_10bbba_evBoxOk 4 ⟨1789, 1791, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_137 :
    b4_10bbba_evBoxOk 4 ⟨1791, 1793, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_138 :
    b4_10bbba_evBoxOk 4 ⟨1793, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_139 :
    b4_10bbba_evBoxOk 4 ⟨1795, 1797, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_140 :
    b4_10bbba_evBoxOk 4 ⟨1797, 1799, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_141 :
    b4_10bbba_evBoxOk 4 ⟨1799, 1801, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_142 :
    b4_10bbba_evBoxOk 4 ⟨1801, 1803, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_143 :
    b4_10bbba_evBoxOk 4 ⟨1803, 1805, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_144 :
    b4_10bbba_evBoxOk 4 ⟨1805, 1807, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_145 :
    b4_10bbba_evBoxOk 4 ⟨1807, 1809, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_146 :
    b4_10bbba_evBoxOk 4 ⟨1809, 1811, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_147 :
    b4_10bbba_evBoxOk 4 ⟨1811, 1813, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_148 :
    b4_10bbba_evBoxOk 4 ⟨1813, 1815, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_149 :
    b4_10bbba_evBoxOk 4 ⟨1815, 1817, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_150 :
    b4_10bbba_evBoxOk 4 ⟨1817, 1819, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_151 :
    b4_10bbba_evBoxOk 4 ⟨1819, 1821, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_152 :
    b4_10bbba_evBoxOk 4 ⟨1821, 1823, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_153 :
    b4_10bbba_evBoxOk 4 ⟨1823, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_154 :
    b4_10bbba_evBoxOk 4 ⟨1825, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_155 :
    b4_10bbba_evBoxOk 4 ⟨1827, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_156 :
    b4_10bbba_evBoxOk 4 ⟨1829, 1831, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_157 :
    b4_10bbba_evBoxOk 4 ⟨1831, 1833, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_158 :
    b4_10bbba_evBoxOk 4 ⟨1833, 1835, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_159 :
    b4_10bbba_evBoxOk 4 ⟨1835, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_160 :
    b4_10bbba_evBoxOk 4 ⟨1837, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_161 :
    b4_10bbba_evBoxOk 4 ⟨1839, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_162 :
    b4_10bbba_evBoxOk 4 ⟨1841, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_163 :
    b4_10bbba_evBoxOk 4 ⟨1843, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_164 :
    b4_10bbba_evBoxOk 4 ⟨1845, 1847, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_165 :
    b4_10bbba_evBoxOk 4 ⟨1847, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_166 :
    b4_10bbba_evBoxOk 4 ⟨1849, 1851, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_167 :
    b4_10bbba_evBoxOk 4 ⟨1851, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_168 :
    b4_10bbba_evBoxOk 4 ⟨1853, 1855, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_169 :
    b4_10bbba_evBoxOk 4 ⟨1855, 1857, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_170 :
    b4_10bbba_evBoxOk 4 ⟨1857, 1859, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_171 :
    b4_10bbba_evBoxOk 4 ⟨1859, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_172 :
    b4_10bbba_evBoxOk 4 ⟨1861, 1863, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_173 :
    b4_10bbba_evBoxOk 4 ⟨1863, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_174 :
    b4_10bbba_evBoxOk 4 ⟨1865, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_175 :
    b4_10bbba_evBoxOk 4 ⟨1867, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_176 :
    b4_10bbba_evBoxOk 4 ⟨1869, 1871, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_177 :
    b4_10bbba_evBoxOk 4 ⟨1871, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_178 :
    b4_10bbba_evBoxOk 4 ⟨1873, 1875, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_179 :
    b4_10bbba_evBoxOk 4 ⟨1875, 1877, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_180 :
    b4_10bbba_evBoxOk 4 ⟨1877, 1879, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_181 :
    b4_10bbba_evBoxOk 4 ⟨1879, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_182 :
    b4_10bbba_evBoxOk 4 ⟨1881, 1883, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_183 :
    b4_10bbba_evBoxOk 4 ⟨1883, 1885, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_184 :
    b4_10bbba_evBoxOk 4 ⟨1885, 1887, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_185 :
    b4_10bbba_evBoxOk 4 ⟨1887, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_186 :
    b4_10bbba_evBoxOk 4 ⟨1889, 1891, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_187 :
    b4_10bbba_evBoxOk 4 ⟨1891, 1893, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_188 :
    b4_10bbba_evBoxOk 4 ⟨1893, 1895, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_189 :
    b4_10bbba_evBoxOk 4 ⟨1895, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_190 :
    b4_10bbba_evBoxOk 4 ⟨1897, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_191 :
    b4_10bbba_evBoxOk 4 ⟨1899, 1903, 256, 21, 8, 2⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_192 :
    b4_10bbba_evBoxOk 4 ⟨1903, 1907, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_193 :
    b4_10bbba_evBoxOk 4 ⟨1907, 1911, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_194 :
    b4_10bbba_evBoxOk 4 ⟨1911, 1915, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_195 :
    b4_10bbba_evBoxOk 4 ⟨1915, 1919, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_196 :
    b4_10bbba_evBoxOk 4 ⟨1919, 1923, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_197 :
    b4_10bbba_evBoxOk 4 ⟨1923, 1927, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_198 :
    b4_10bbba_evBoxOk 4 ⟨1927, 1931, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_199 :
    b4_10bbba_evBoxOk 4 ⟨1931, 1935, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_200 :
    b4_10bbba_evBoxOk 4 ⟨1935, 1939, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_201 :
    b4_10bbba_evBoxOk 4 ⟨1939, 1943, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_202 :
    b4_10bbba_evBoxOk 4 ⟨1943, 1947, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_203 :
    b4_10bbba_evBoxOk 4 ⟨1947, 1951, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_204 :
    b4_10bbba_evBoxOk 4 ⟨1951, 1955, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_205 :
    b4_10bbba_evBoxOk 4 ⟨1955, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_206 :
    b4_10bbba_evBoxOk 4 ⟨1959, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_207 :
    b4_10bbba_evBoxOk 4 ⟨1963, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_208 :
    b4_10bbba_evBoxOk 4 ⟨1967, 1971, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_209 :
    b4_10bbba_evBoxOk 4 ⟨1971, 1975, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_210 :
    b4_10bbba_evBoxOk 4 ⟨1975, 1979, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_211 :
    b4_10bbba_evBoxOk 4 ⟨1979, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_212 :
    b4_10bbba_evBoxOk 4 ⟨1983, 1987, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_213 :
    b4_10bbba_evBoxOk 4 ⟨1987, 1991, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_214 :
    b4_10bbba_evBoxOk 4 ⟨1991, 1995, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_215 :
    b4_10bbba_evBoxOk 4 ⟨1995, 1999, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_216 :
    b4_10bbba_evBoxOk 4 ⟨1999, 2003, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_217 :
    b4_10bbba_evBoxOk 4 ⟨2003, 2007, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_218 :
    b4_10bbba_evBoxOk 4 ⟨2007, 2011, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_219 :
    b4_10bbba_evBoxOk 4 ⟨2011, 2015, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_220 :
    b4_10bbba_evBoxOk 4 ⟨2015, 2019, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_221 :
    b4_10bbba_evBoxOk 4 ⟨2019, 2023, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_222 :
    b4_10bbba_evBoxOk 4 ⟨2023, 2027, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_223 :
    b4_10bbba_evBoxOk 4 ⟨2027, 2031, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_224 :
    b4_10bbba_evBoxOk 4 ⟨2031, 2035, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_225 :
    b4_10bbba_evBoxOk 4 ⟨2035, 2039, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_226 :
    b4_10bbba_evBoxOk 4 ⟨2039, 2043, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_227 :
    b4_10bbba_evBoxOk 4 ⟨2043, 2047, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_228 :
    b4_10bbba_evBoxOk 4 ⟨2047, 2051, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_229 :
    b4_10bbba_evBoxOk 4 ⟨2051, 2055, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_230 :
    b4_10bbba_evBoxOk 4 ⟨2055, 2059, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_231 :
    b4_10bbba_evBoxOk 4 ⟨2059, 2063, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_232 :
    b4_10bbba_evBoxOk 4 ⟨2063, 2067, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_233 :
    b4_10bbba_evBoxOk 4 ⟨2067, 2071, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_234 :
    b4_10bbba_evBoxOk 4 ⟨2071, 2075, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_235 :
    b4_10bbba_evBoxOk 4 ⟨2075, 2079, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_236 :
    b4_10bbba_evBoxOk 4 ⟨2079, 2083, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_237 :
    b4_10bbba_evBoxOk 4 ⟨2083, 2087, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_238 :
    b4_10bbba_evBoxOk 4 ⟨2087, 2091, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_239 :
    b4_10bbba_evBoxOk 4 ⟨2091, 2095, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_240 :
    b4_10bbba_evBoxOk 4 ⟨2095, 2099, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_241 :
    b4_10bbba_evBoxOk 4 ⟨2099, 2103, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_242 :
    b4_10bbba_evBoxOk 4 ⟨2103, 2107, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_243 :
    b4_10bbba_evBoxOk 4 ⟨2107, 2111, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_244 :
    b4_10bbba_evBoxOk 4 ⟨2111, 2115, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_245 :
    b4_10bbba_evBoxOk 4 ⟨2115, 2119, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_246 :
    b4_10bbba_evBoxOk 4 ⟨2119, 2123, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_247 :
    b4_10bbba_evBoxOk 4 ⟨2123, 2127, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_248 :
    b4_10bbba_evBoxOk 4 ⟨2127, 2131, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_249 :
    b4_10bbba_evBoxOk 4 ⟨2131, 2135, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_250 :
    b4_10bbba_evBoxOk 4 ⟨2135, 2139, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_251 :
    b4_10bbba_evBoxOk 4 ⟨2139, 2143, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_252 :
    b4_10bbba_evBoxOk 4 ⟨2143, 2147, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_253 :
    b4_10bbba_evBoxOk 4 ⟨2147, 2151, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_254 :
    b4_10bbba_evBoxOk 4 ⟨2151, 2155, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_255 :
    b4_10bbba_evBoxOk 4 ⟨2155, 2159, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_256 :
    b4_10bbba_evBoxOk 4 ⟨2159, 2163, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_257 :
    b4_10bbba_evBoxOk 4 ⟨2163, 2167, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_258 :
    b4_10bbba_evBoxOk 4 ⟨2167, 2171, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_259 :
    b4_10bbba_evBoxOk 4 ⟨2171, 2175, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_260 :
    b4_10bbba_evBoxOk 4 ⟨2175, 2179, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_261 :
    b4_10bbba_evBoxOk 4 ⟨2179, 2183, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_262 :
    b4_10bbba_evBoxOk 4 ⟨2183, 2187, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_263 :
    b4_10bbba_evBoxOk 4 ⟨2187, 2191, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_264 :
    b4_10bbba_evBoxOk 4 ⟨2191, 2195, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_265 :
    b4_10bbba_evBoxOk 4 ⟨2195, 2199, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_266 :
    b4_10bbba_evBoxOk 4 ⟨2199, 2203, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_267 :
    b4_10bbba_evBoxOk 4 ⟨2203, 2207, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_268 :
    b4_10bbba_evBoxOk 4 ⟨2207, 2211, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_269 :
    b4_10bbba_evBoxOk 4 ⟨2211, 2215, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_270 :
    b4_10bbba_evBoxOk 4 ⟨2215, 2219, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_271 :
    b4_10bbba_evBoxOk 4 ⟨2219, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_272 :
    b4_10bbba_evBoxOk 4 ⟨2223, 2227, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_273 :
    b4_10bbba_evBoxOk 4 ⟨2227, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_274 :
    b4_10bbba_evBoxOk 4 ⟨2231, 2235, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_275 :
    b4_10bbba_evBoxOk 4 ⟨2235, 2239, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_276 :
    b4_10bbba_evBoxOk 4 ⟨2239, 2243, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_277 :
    b4_10bbba_evBoxOk 4 ⟨2243, 2247, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_278 :
    b4_10bbba_evBoxOk 4 ⟨2247, 2251, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_279 :
    b4_10bbba_evBoxOk 4 ⟨2251, 2255, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_280 :
    b4_10bbba_evBoxOk 4 ⟨2255, 2259, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_281 :
    b4_10bbba_evBoxOk 4 ⟨2259, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_282 :
    b4_10bbba_evBoxOk 4 ⟨2263, 2267, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_283 :
    b4_10bbba_evBoxOk 4 ⟨2267, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_284 :
    b4_10bbba_evBoxOk 4 ⟨2271, 2275, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_285 :
    b4_10bbba_evBoxOk 4 ⟨2275, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_286 :
    b4_10bbba_evBoxOk 4 ⟨2279, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_287 :
    b4_10bbba_evBoxOk 4 ⟨2283, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_288 :
    b4_10bbba_evBoxOk 4 ⟨2287, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_289 :
    b4_10bbba_evBoxOk 4 ⟨2291, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_290 :
    b4_10bbba_evBoxOk 4 ⟨2295, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_291 :
    b4_10bbba_evBoxOk 4 ⟨2299, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_292 :
    b4_10bbba_evBoxOk 4 ⟨2303, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_293 :
    b4_10bbba_evBoxOk 4 ⟨2307, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_294 :
    b4_10bbba_evBoxOk 4 ⟨2311, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_295 :
    b4_10bbba_evBoxOk 4 ⟨2315, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_296 :
    b4_10bbba_evBoxOk 4 ⟨2319, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_297 :
    b4_10bbba_evBoxOk 4 ⟨2323, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_298 :
    b4_10bbba_evBoxOk 4 ⟨2327, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_299 :
    b4_10bbba_evBoxOk 4 ⟨2331, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_300 :
    b4_10bbba_evBoxOk 4 ⟨2335, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_301 :
    b4_10bbba_evBoxOk 4 ⟨2339, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_302 :
    b4_10bbba_evBoxOk 4 ⟨2343, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_303 :
    b4_10bbba_evBoxOk 4 ⟨2347, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_304 :
    b4_10bbba_evBoxOk 4 ⟨2351, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_305 :
    b4_10bbba_evBoxOk 4 ⟨2355, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_306 :
    b4_10bbba_evBoxOk 4 ⟨2359, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_307 :
    b4_10bbba_evBoxOk 4 ⟨2363, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_308 :
    b4_10bbba_evBoxOk 4 ⟨2367, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_309 :
    b4_10bbba_evBoxOk 4 ⟨2371, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_310 :
    b4_10bbba_evBoxOk 4 ⟨2375, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_311 :
    b4_10bbba_evBoxOk 4 ⟨2379, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_312 :
    b4_10bbba_evBoxOk 4 ⟨2383, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_313 :
    b4_10bbba_evBoxOk 4 ⟨2387, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_314 :
    b4_10bbba_evBoxOk 4 ⟨2391, 2395, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_315 :
    b4_10bbba_evBoxOk 4 ⟨2395, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_316 :
    b4_10bbba_evBoxOk 4 ⟨2399, 2403, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_317 :
    b4_10bbba_evBoxOk 4 ⟨2403, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_318 :
    b4_10bbba_evBoxOk 4 ⟨2407, 2411, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_319 :
    b4_10bbba_evBoxOk 4 ⟨2411, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_320 :
    b4_10bbba_evBoxOk 4 ⟨2415, 2419, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_321 :
    b4_10bbba_evBoxOk 4 ⟨2419, 2423, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_322 :
    b4_10bbba_evBoxOk 4 ⟨2423, 2427, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_323 :
    b4_10bbba_evBoxOk 4 ⟨2427, 2431, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_324 :
    b4_10bbba_evBoxOk 4 ⟨2431, 2435, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_325 :
    b4_10bbba_evBoxOk 4 ⟨2435, 2439, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_326 :
    b4_10bbba_evBoxOk 4 ⟨2439, 2443, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_327 :
    b4_10bbba_evBoxOk 4 ⟨2443, 2447, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_328 :
    b4_10bbba_evBoxOk 4 ⟨2447, 2451, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_329 :
    b4_10bbba_evBoxOk 4 ⟨2451, 2455, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_330 :
    b4_10bbba_evBoxOk 4 ⟨2455, 2459, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_331 :
    b4_10bbba_evBoxOk 4 ⟨2459, 2463, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_332 :
    b4_10bbba_evBoxOk 4 ⟨2463, 2467, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_333 :
    b4_10bbba_evBoxOk 4 ⟨2467, 2471, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_334 :
    b4_10bbba_evBoxOk 4 ⟨2471, 2475, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_335 :
    b4_10bbba_evBoxOk 4 ⟨2475, 2479, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_336 :
    b4_10bbba_evBoxOk 4 ⟨2479, 2483, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_337 :
    b4_10bbba_evBoxOk 4 ⟨2483, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_338 :
    b4_10bbba_evBoxOk 4 ⟨2487, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_339 :
    b4_10bbba_evBoxOk 4 ⟨2491, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_340 :
    b4_10bbba_evBoxOk 4 ⟨2495, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_341 :
    b4_10bbba_evBoxOk 4 ⟨2499, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_342 :
    b4_10bbba_evBoxOk 4 ⟨2503, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_343 :
    b4_10bbba_evBoxOk 4 ⟨2507, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_344 :
    b4_10bbba_evBoxOk 4 ⟨2511, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_345 :
    b4_10bbba_evBoxOk 4 ⟨2515, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_346 :
    b4_10bbba_evBoxOk 4 ⟨2519, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_347 :
    b4_10bbba_evBoxOk 4 ⟨2523, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_348 :
    b4_10bbba_evBoxOk 4 ⟨2527, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_349 :
    b4_10bbba_evBoxOk 4 ⟨2531, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_350 :
    b4_10bbba_evBoxOk 4 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_351 :
    b4_10bbba_evBoxOk 4 ⟨2539, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_352 :
    b4_10bbba_evBoxOk 4 ⟨2543, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_353 :
    b4_10bbba_evBoxOk 4 ⟨2547, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_354 :
    b4_10bbba_evBoxOk 4 ⟨2551, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_355 :
    b4_10bbba_evBoxOk 4 ⟨2555, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_356 :
    b4_10bbba_evBoxOk 4 ⟨2559, 2563, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_357 :
    b4_10bbba_evBoxOk 4 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_358 :
    b4_10bbba_evBoxOk 4 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_359 :
    b4_10bbba_evBoxOk 4 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_360 :
    b4_10bbba_evBoxOk 4 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_361 :
    b4_10bbba_evBoxOk 4 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_362 :
    b4_10bbba_evBoxOk 4 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_363 :
    b4_10bbba_evBoxOk 4 ⟨2587, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_364 :
    b4_10bbba_evBoxOk 4 ⟨2591, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_365 :
    b4_10bbba_evBoxOk 4 ⟨2595, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_366 :
    b4_10bbba_evBoxOk 4 ⟨2599, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_367 :
    b4_10bbba_evBoxOk 4 ⟨2603, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_368 :
    b4_10bbba_evBoxOk 4 ⟨2607, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_369 :
    b4_10bbba_evBoxOk 4 ⟨2611, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_370 :
    b4_10bbba_evBoxOk 4 ⟨2615, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_371 :
    b4_10bbba_evBoxOk 4 ⟨2619, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_372 :
    b4_10bbba_evBoxOk 4 ⟨2623, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_373 :
    b4_10bbba_evBoxOk 4 ⟨2627, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_374 :
    b4_10bbba_evBoxOk 4 ⟨2631, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_375 :
    b4_10bbba_evBoxOk 4 ⟨2635, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_376 :
    b4_10bbba_evBoxOk 4 ⟨2639, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_377 :
    b4_10bbba_evBoxOk 4 ⟨2643, 2651, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_378 :
    b4_10bbba_evBoxOk 4 ⟨2651, 2659, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_379 :
    b4_10bbba_evBoxOk 4 ⟨2659, 2667, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_380 :
    b4_10bbba_evBoxOk 4 ⟨2667, 2675, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_381 :
    b4_10bbba_evBoxOk 4 ⟨2675, 2683, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_382 :
    b4_10bbba_evBoxOk 4 ⟨2683, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_383 :
    b4_10bbba_evBoxOk 4 ⟨2691, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_384 :
    b4_10bbba_evBoxOk 4 ⟨2699, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_385 :
    b4_10bbba_evBoxOk 4 ⟨2707, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_386 :
    b4_10bbba_evBoxOk 4 ⟨2715, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_387 :
    b4_10bbba_evBoxOk 4 ⟨2723, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_388 :
    b4_10bbba_evBoxOk 4 ⟨2731, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_389 :
    b4_10bbba_evBoxOk 4 ⟨2739, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_390 :
    b4_10bbba_evBoxOk 4 ⟨2747, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_391 :
    b4_10bbba_evBoxOk 4 ⟨2755, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_392 :
    b4_10bbba_evBoxOk 4 ⟨2763, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_393 :
    b4_10bbba_evBoxOk 4 ⟨2771, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_394 :
    b4_10bbba_evBoxOk 4 ⟨2779, 2787, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_395 :
    b4_10bbba_evBoxOk 4 ⟨2787, 2795, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_396 :
    b4_10bbba_evBoxOk 4 ⟨2795, 2803, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_397 :
    b4_10bbba_evBoxOk 4 ⟨2803, 2811, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_398 :
    b4_10bbba_evBoxOk 4 ⟨2811, 2819, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_399 :
    b4_10bbba_evBoxOk 4 ⟨2819, 2827, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_400 :
    b4_10bbba_evBoxOk 4 ⟨2827, 2835, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_401 :
    b4_10bbba_evBoxOk 4 ⟨2835, 2843, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_402 :
    b4_10bbba_evBoxOk 4 ⟨2843, 2851, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_403 :
    b4_10bbba_evBoxOk 4 ⟨2851, 2867, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_404 :
    b4_10bbba_evBoxOk 4 ⟨2867, 2883, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_405 :
    b4_10bbba_evBoxOk 4 ⟨2883, 2899, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_406 :
    b4_10bbba_evBoxOk 4 ⟨2899, 2915, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_407 :
    b4_10bbba_evBoxOk 4 ⟨2915, 2931, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_408 :
    b4_10bbba_evBoxOk 4 ⟨2931, 2947, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_409 :
    b4_10bbba_evBoxOk 4 ⟨2947, 2963, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_410 :
    b4_10bbba_evBoxOk 4 ⟨2963, 2979, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_411 :
    b4_10bbba_evBoxOk 4 ⟨2979, 2995, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_412 :
    b4_10bbba_evBoxOk 4 ⟨2995, 3011, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_413 :
    b4_10bbba_evBoxOk 4 ⟨3011, 3027, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_414 :
    b4_10bbba_evBoxOk 4 ⟨3027, 3043, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_415 :
    b4_10bbba_evBoxOk 4 ⟨3043, 3059, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_416 :
    b4_10bbba_evBoxOk 4 ⟨3059, 3075, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_417 :
    b4_10bbba_evBoxOk 4 ⟨3075, 3091, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_418 :
    b4_10bbba_evBoxOk 4 ⟨3091, 3107, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_419 :
    b4_10bbba_evBoxOk 4 ⟨3107, 3123, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_420 :
    b4_10bbba_evBoxOk 4 ⟨3123, 3139, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_421 :
    b4_10bbba_evBoxOk 4 ⟨3139, 3155, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_422 :
    b4_10bbba_evBoxOk 4 ⟨3155, 3171, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_423 :
    b4_10bbba_evBoxOk 4 ⟨3171, 3187, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_424 :
    b4_10bbba_evBoxOk 4 ⟨3187, 3203, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_425 :
    b4_10bbba_evBoxOk 4 ⟨3203, 3219, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_426 :
    b4_10bbba_evBoxOk 4 ⟨3219, 3251, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_427 :
    b4_10bbba_evBoxOk 4 ⟨3251, 3283, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_428 :
    b4_10bbba_evBoxOk 4 ⟨3283, 3315, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_429 :
    b4_10bbba_evBoxOk 4 ⟨3315, 3347, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_430 :
    b4_10bbba_evBoxOk 4 ⟨3347, 3379, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_431 :
    b4_10bbba_evBoxOk 4 ⟨3379, 3411, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_432 :
    b4_10bbba_evBoxOk 4 ⟨3411, 3443, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_433 :
    b4_10bbba_evBoxOk 4 ⟨3443, 3475, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_434 :
    b4_10bbba_evBoxOk 4 ⟨3475, 3507, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_435 :
    b4_10bbba_evBoxOk 4 ⟨3507, 3539, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_436 :
    b4_10bbba_evBoxOk 4 ⟨3539, 3571, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_437 :
    b4_10bbba_evBoxOk 4 ⟨3571, 3603, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_438 :
    b4_10bbba_evBoxOk 4 ⟨3603, 3635, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_439 :
    b4_10bbba_evBoxOk 4 ⟨3635, 3667, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_440 :
    b4_10bbba_evBoxOk 4 ⟨3667, 3699, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_441 :
    b4_10bbba_evBoxOk 4 ⟨3699, 3731, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_442 :
    b4_10bbba_evBoxOk 4 ⟨3731, 3763, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_443 :
    b4_10bbba_evBoxOk 4 ⟨3763, 3795, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_444 :
    b4_10bbba_evBoxOk 4 ⟨3795, 3827, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_445 :
    b4_10bbba_evBoxOk 4 ⟨3827, 3859, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_446 :
    b4_10bbba_evBoxOk 4 ⟨3859, 3891, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_447 :
    b4_10bbba_evBoxOk 4 ⟨3891, 3955, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_448 :
    b4_10bbba_evBoxOk 4 ⟨3955, 4019, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_449 :
    b4_10bbba_evBoxOk 4 ⟨4019, 4083, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_450 :
    b4_10bbba_evBoxOk 4 ⟨4083, 4147, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_451 :
    b4_10bbba_evBoxOk 4 ⟨4147, 4211, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_452 :
    b4_10bbba_evBoxOk 4 ⟨4211, 4275, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_453 :
    b4_10bbba_evBoxOk 4 ⟨4275, 4339, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_454 :
    b4_10bbba_evBoxOk 4 ⟨4339, 4403, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_455 :
    b4_10bbba_evBoxOk 4 ⟨4403, 4467, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_456 :
    b4_10bbba_evBoxOk 4 ⟨4467, 4531, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_457 :
    b4_10bbba_evBoxOk 4 ⟨4531, 4595, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_458 :
    b4_10bbba_evBoxOk 4 ⟨4595, 4659, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_459 :
    b4_10bbba_evBoxOk 4 ⟨4659, 4723, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_460 :
    b4_10bbba_evBoxOk 4 ⟨4723, 4787, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_461 :
    b4_10bbba_evBoxOk 4 ⟨4787, 4851, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_462 :
    b4_10bbba_evBoxOk 4 ⟨4851, 4915, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_463 :
    b4_10bbba_evBoxOk 4 ⟨4915, 4979, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_464 :
    b4_10bbba_evBoxOk 4 ⟨4979, 5043, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_465 :
    b4_10bbba_evBoxOk 4 ⟨5043, 5107, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_466 :
    b4_10bbba_evBoxOk 4 ⟨5107, 5171, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_467 :
    b4_10bbba_evBoxOk 4 ⟨5171, 5235, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_468 :
    b4_10bbba_evBoxOk 4 ⟨5235, 5363, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_469 :
    b4_10bbba_evBoxOk 4 ⟨5363, 5491, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_470 :
    b4_10bbba_evBoxOk 4 ⟨5491, 5619, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_471 :
    b4_10bbba_evBoxOk 4 ⟨5619, 5747, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_472 :
    b4_10bbba_evBoxOk 4 ⟨5747, 5875, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_473 :
    b4_10bbba_evBoxOk 4 ⟨5875, 6003, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_474 :
    b4_10bbba_evBoxOk 4 ⟨6003, 6131, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_475 :
    b4_10bbba_evBoxOk 4 ⟨6131, 6259, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_476 :
    b4_10bbba_evBoxOk 4 ⟨6259, 6387, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_477 :
    b4_10bbba_evBoxOk 4 ⟨6387, 6515, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_478 :
    b4_10bbba_evBoxOk 4 ⟨6515, 6643, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_479 :
    b4_10bbba_evBoxOk 4 ⟨6643, 6771, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_480 :
    b4_10bbba_evBoxOk 4 ⟨6771, 6899, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_481 :
    b4_10bbba_evBoxOk 4 ⟨6899, 7027, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_482 :
    b4_10bbba_evBoxOk 4 ⟨7027, 7155, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_483 :
    b4_10bbba_evBoxOk 4 ⟨7155, 7283, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_484 :
    b4_10bbba_evBoxOk 4 ⟨7283, 7411, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_485 :
    b4_10bbba_evBoxOk 4 ⟨7411, 7539, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_486 :
    b4_10bbba_evBoxOk 4 ⟨7539, 7667, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_487 :
    b4_10bbba_evBoxOk 4 ⟨7667, 7795, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_488 :
    b4_10bbba_evBoxOk 4 ⟨7795, 7923, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_489 :
    b4_10bbba_evBoxOk 4 ⟨7923, 8179, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_490 :
    b4_10bbba_evBoxOk 4 ⟨8179, 8435, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_491 :
    b4_10bbba_evBoxOk 4 ⟨8435, 8691, 256, 8, 5, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_492 :
    b4_10bbba_evBoxOk 4 ⟨8691, 8947, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_493 :
    b4_10bbba_evBoxOk 4 ⟨8947, 9203, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_494 :
    b4_10bbba_evBoxOk 4 ⟨9203, 9459, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_495 :
    b4_10bbba_evBoxOk 4 ⟨9459, 9715, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_496 :
    b4_10bbba_evBoxOk 4 ⟨9715, 9971, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_497 :
    b4_10bbba_evBoxOk 4 ⟨9971, 10227, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_498 :
    b4_10bbba_evBoxOk 4 ⟨10227, 10483, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_499 :
    b4_10bbba_evBoxOk 4 ⟨10483, 10739, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_500 :
    b4_10bbba_evBoxOk 4 ⟨10739, 10995, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_501 :
    b4_10bbba_evBoxOk 4 ⟨10995, 11251, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_502 :
    b4_10bbba_evBoxOk 4 ⟨11251, 11507, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_503 :
    b4_10bbba_evBoxOk 4 ⟨11507, 11763, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_504 :
    b4_10bbba_evBoxOk 4 ⟨11763, 12019, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_505 :
    b4_10bbba_evBoxOk 4 ⟨12019, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      797 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      5 1 (b4_10bbba_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_59 <|
  hr
private theorem b4_10bbba_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      1759 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      797 128 (b4_10bbba_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_119 <|
  hr
private theorem b4_10bbba_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      1877 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      1759 256 (b4_10bbba_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_179 <|
  hr
private theorem b4_10bbba_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      2095 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      1877 256 (b4_10bbba_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_239 <|
  hr
private theorem b4_10bbba_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      2335 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      2095 256 (b4_10bbba_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_299 <|
  hr
private theorem b4_10bbba_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      2575 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      2335 256 (b4_10bbba_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_359 <|
  hr
private theorem b4_10bbba_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      3123 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      2575 256 (b4_10bbba_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_419 <|
  hr
private theorem b4_10bbba_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      6771 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      3123 256 (b4_10bbba_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_479 <|
  hr
private theorem b4_10bbba_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      6771 256 b4_10bbba_ev4_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev4_505 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_10bbba_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      4 48 1
      5 1 b4_10bbba_ev4_boxes = true :=
  b4_10bbba_ev4_ok_s0 <|
  b4_10bbba_ev4_ok_s1 <|
  b4_10bbba_ev4_ok_s2 <|
  b4_10bbba_ev4_ok_s3 <|
  b4_10bbba_ev4_ok_s4 <|
  b4_10bbba_ev4_ok_s5 <|
  b4_10bbba_ev4_ok_s6 <|
  b4_10bbba_ev4_ok_s7 <|
  b4_10bbba_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
