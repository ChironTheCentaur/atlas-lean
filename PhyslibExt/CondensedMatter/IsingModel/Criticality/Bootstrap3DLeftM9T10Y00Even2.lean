/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T10Y00Core

/-!
# Mixed Even Chunk 2 for `[0.51675,0.517]x[1.40225,1.4025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t10y_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10y_00_ev4_0 :
    m9t10y_00_evBoxOk 4 ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_1 :
    m9t10y_00_evBoxOk 4 ⟨641, 643, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_2 :
    m9t10y_00_evBoxOk 4 ⟨643, 647, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_3 :
    m9t10y_00_evBoxOk 4 ⟨647, 651, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_4 :
    m9t10y_00_evBoxOk 4 ⟨651, 655, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_5 :
    m9t10y_00_evBoxOk 4 ⟨655, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_6 :
    m9t10y_00_evBoxOk 4 ⟨659, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_7 :
    m9t10y_00_evBoxOk 4 ⟨663, 665, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_8 :
    m9t10y_00_evBoxOk 4 ⟨665, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_9 :
    m9t10y_00_evBoxOk 4 ⟨667, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_10 :
    m9t10y_00_evBoxOk 4 ⟨669, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_11 :
    m9t10y_00_evBoxOk 4 ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_12 :
    m9t10y_00_evBoxOk 4 ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_13 :
    m9t10y_00_evBoxOk 4 ⟨675, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_14 :
    m9t10y_00_evBoxOk 4 ⟨677, 679, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_15 :
    m9t10y_00_evBoxOk 4 ⟨679, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_16 :
    m9t10y_00_evBoxOk 4 ⟨681, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_17 :
    m9t10y_00_evBoxOk 4 ⟨683, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_18 :
    m9t10y_00_evBoxOk 4 ⟨685, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_19 :
    m9t10y_00_evBoxOk 4 ⟨687, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_20 :
    m9t10y_00_evBoxOk 4 ⟨689, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_21 :
    m9t10y_00_evBoxOk 4 ⟨691, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_22 :
    m9t10y_00_evBoxOk 4 ⟨693, 695, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_23 :
    m9t10y_00_evBoxOk 4 ⟨695, 697, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_24 :
    m9t10y_00_evBoxOk 4 ⟨697, 701, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_25 :
    m9t10y_00_evBoxOk 4 ⟨701, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_26 :
    m9t10y_00_evBoxOk 4 ⟨705, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_27 :
    m9t10y_00_evBoxOk 4 ⟨709, 713, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_28 :
    m9t10y_00_evBoxOk 4 ⟨713, 717, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_29 :
    m9t10y_00_evBoxOk 4 ⟨717, 721, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_30 :
    m9t10y_00_evBoxOk 4 ⟨721, 725, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_31 :
    m9t10y_00_evBoxOk 4 ⟨725, 729, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_32 :
    m9t10y_00_evBoxOk 4 ⟨729, 733, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_33 :
    m9t10y_00_evBoxOk 4 ⟨733, 737, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_34 :
    m9t10y_00_evBoxOk 4 ⟨737, 741, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_35 :
    m9t10y_00_evBoxOk 4 ⟨741, 745, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_36 :
    m9t10y_00_evBoxOk 4 ⟨745, 749, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_37 :
    m9t10y_00_evBoxOk 4 ⟨749, 753, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_38 :
    m9t10y_00_evBoxOk 4 ⟨753, 757, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_39 :
    m9t10y_00_evBoxOk 4 ⟨757, 761, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_40 :
    m9t10y_00_evBoxOk 4 ⟨761, 765, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_41 :
    m9t10y_00_evBoxOk 4 ⟨765, 769, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_42 :
    m9t10y_00_evBoxOk 4 ⟨769, 773, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_43 :
    m9t10y_00_evBoxOk 4 ⟨773, 777, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_44 :
    m9t10y_00_evBoxOk 4 ⟨777, 781, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_45 :
    m9t10y_00_evBoxOk 4 ⟨781, 785, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_46 :
    m9t10y_00_evBoxOk 4 ⟨785, 789, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_47 :
    m9t10y_00_evBoxOk 4 ⟨789, 793, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_48 :
    m9t10y_00_evBoxOk 4 ⟨793, 797, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_49 :
    m9t10y_00_evBoxOk 4 ⟨797, 801, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_50 :
    m9t10y_00_evBoxOk 4 ⟨801, 805, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_51 :
    m9t10y_00_evBoxOk 4 ⟨805, 809, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_52 :
    m9t10y_00_evBoxOk 4 ⟨809, 813, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_53 :
    m9t10y_00_evBoxOk 4 ⟨813, 817, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_54 :
    m9t10y_00_evBoxOk 4 ⟨817, 821, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_55 :
    m9t10y_00_evBoxOk 4 ⟨821, 825, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_56 :
    m9t10y_00_evBoxOk 4 ⟨825, 829, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_57 :
    m9t10y_00_evBoxOk 4 ⟨829, 833, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_58 :
    m9t10y_00_evBoxOk 4 ⟨833, 837, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_59 :
    m9t10y_00_evBoxOk 4 ⟨837, 841, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_60 :
    m9t10y_00_evBoxOk 4 ⟨841, 843, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_61 :
    m9t10y_00_evBoxOk 4 ⟨843, 845, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_62 :
    m9t10y_00_evBoxOk 4 ⟨845, 847, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_63 :
    m9t10y_00_evBoxOk 4 ⟨847, 849, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_64 :
    m9t10y_00_evBoxOk 4 ⟨849, 851, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_65 :
    m9t10y_00_evBoxOk 4 ⟨851, 853, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_66 :
    m9t10y_00_evBoxOk 4 ⟨853, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_67 :
    m9t10y_00_evBoxOk 4 ⟨855, 857, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_68 :
    m9t10y_00_evBoxOk 4 ⟨857, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_69 :
    m9t10y_00_evBoxOk 4 ⟨859, 861, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_70 :
    m9t10y_00_evBoxOk 4 ⟨861, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_71 :
    m9t10y_00_evBoxOk 4 ⟨863, 865, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_72 :
    m9t10y_00_evBoxOk 4 ⟨865, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_73 :
    m9t10y_00_evBoxOk 4 ⟨867, 869, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_74 :
    m9t10y_00_evBoxOk 4 ⟨869, 871, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_75 :
    m9t10y_00_evBoxOk 4 ⟨871, 873, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_76 :
    m9t10y_00_evBoxOk 4 ⟨873, 875, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_77 :
    m9t10y_00_evBoxOk 4 ⟨875, 877, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_78 :
    m9t10y_00_evBoxOk 4 ⟨877, 879, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_79 :
    m9t10y_00_evBoxOk 4 ⟨879, 881, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_80 :
    m9t10y_00_evBoxOk 4 ⟨881, 883, 128, 21, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_81 :
    m9t10y_00_evBoxOk 4 ⟨883, 884, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_82 :
    m9t10y_00_evBoxOk 4 ⟨884, 885, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_83 :
    m9t10y_00_evBoxOk 4 ⟨885, 886, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_84 :
    m9t10y_00_evBoxOk 4 ⟨886, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_85 :
    m9t10y_00_evBoxOk 4 ⟨887, 888, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_86 :
    m9t10y_00_evBoxOk 4 ⟨888, 889, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_87 :
    m9t10y_00_evBoxOk 4 ⟨889, 890, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_88 :
    m9t10y_00_evBoxOk 4 ⟨890, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_89 :
    m9t10y_00_evBoxOk 4 ⟨891, 892, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_90 :
    m9t10y_00_evBoxOk 4 ⟨892, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_91 :
    m9t10y_00_evBoxOk 4 ⟨893, 894, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_92 :
    m9t10y_00_evBoxOk 4 ⟨894, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_93 :
    m9t10y_00_evBoxOk 4 ⟨895, 896, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_94 :
    m9t10y_00_evBoxOk 4 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_95 :
    m9t10y_00_evBoxOk 4 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_96 :
    m9t10y_00_evBoxOk 4 ⟨898, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_97 :
    m9t10y_00_evBoxOk 4 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_98 :
    m9t10y_00_evBoxOk 4 ⟨900, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_99 :
    m9t10y_00_evBoxOk 4 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_100 :
    m9t10y_00_evBoxOk 4 ⟨902, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_101 :
    m9t10y_00_evBoxOk 4 ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_102 :
    m9t10y_00_evBoxOk 4 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_103 :
    m9t10y_00_evBoxOk 4 ⟨905, 906, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_104 :
    m9t10y_00_evBoxOk 4 ⟨906, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_105 :
    m9t10y_00_evBoxOk 4 ⟨907, 908, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_106 :
    m9t10y_00_evBoxOk 4 ⟨908, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_107 :
    m9t10y_00_evBoxOk 4 ⟨909, 910, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_108 :
    m9t10y_00_evBoxOk 4 ⟨910, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_109 :
    m9t10y_00_evBoxOk 4 ⟨911, 912, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_110 :
    m9t10y_00_evBoxOk 4 ⟨456, 457, 64, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_111 :
    m9t10y_00_evBoxOk 4 ⟨457, 458, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_112 :
    m9t10y_00_evBoxOk 4 ⟨458, 459, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_113 :
    m9t10y_00_evBoxOk 4 ⟨459, 460, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_114 :
    m9t10y_00_evBoxOk 4 ⟨460, 461, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_115 :
    m9t10y_00_evBoxOk 4 ⟨461, 462, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_116 :
    m9t10y_00_evBoxOk 4 ⟨462, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_117 :
    m9t10y_00_evBoxOk 4 ⟨463, 464, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_118 :
    m9t10y_00_evBoxOk 4 ⟨464, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_119 :
    m9t10y_00_evBoxOk 4 ⟨465, 466, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_120 :
    m9t10y_00_evBoxOk 4 ⟨466, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_121 :
    m9t10y_00_evBoxOk 4 ⟨467, 468, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_122 :
    m9t10y_00_evBoxOk 4 ⟨468, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_123 :
    m9t10y_00_evBoxOk 4 ⟨469, 470, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_124 :
    m9t10y_00_evBoxOk 4 ⟨470, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_125 :
    m9t10y_00_evBoxOk 4 ⟨471, 472, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_126 :
    m9t10y_00_evBoxOk 4 ⟨472, 473, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_127 :
    m9t10y_00_evBoxOk 4 ⟨473, 474, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_128 :
    m9t10y_00_evBoxOk 4 ⟨474, 475, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_129 :
    m9t10y_00_evBoxOk 4 ⟨475, 476, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_130 :
    m9t10y_00_evBoxOk 4 ⟨476, 477, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_131 :
    m9t10y_00_evBoxOk 4 ⟨477, 478, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_132 :
    m9t10y_00_evBoxOk 4 ⟨478, 479, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_133 :
    m9t10y_00_evBoxOk 4 ⟨479, 480, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_134 :
    m9t10y_00_evBoxOk 4 ⟨480, 481, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_135 :
    m9t10y_00_evBoxOk 4 ⟨481, 482, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_136 :
    m9t10y_00_evBoxOk 4 ⟨482, 483, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_137 :
    m9t10y_00_evBoxOk 4 ⟨483, 484, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_138 :
    m9t10y_00_evBoxOk 4 ⟨484, 485, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_139 :
    m9t10y_00_evBoxOk 4 ⟨485, 486, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_140 :
    m9t10y_00_evBoxOk 4 ⟨486, 487, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_141 :
    m9t10y_00_evBoxOk 4 ⟨487, 488, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_142 :
    m9t10y_00_evBoxOk 4 ⟨488, 489, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_143 :
    m9t10y_00_evBoxOk 4 ⟨489, 490, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_144 :
    m9t10y_00_evBoxOk 4 ⟨490, 491, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_145 :
    m9t10y_00_evBoxOk 4 ⟨491, 492, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_146 :
    m9t10y_00_evBoxOk 4 ⟨492, 493, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_147 :
    m9t10y_00_evBoxOk 4 ⟨493, 494, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_148 :
    m9t10y_00_evBoxOk 4 ⟨494, 495, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_149 :
    m9t10y_00_evBoxOk 4 ⟨495, 496, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_150 :
    m9t10y_00_evBoxOk 4 ⟨496, 497, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_151 :
    m9t10y_00_evBoxOk 4 ⟨497, 498, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_152 :
    m9t10y_00_evBoxOk 4 ⟨498, 499, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_153 :
    m9t10y_00_evBoxOk 4 ⟨499, 500, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_154 :
    m9t10y_00_evBoxOk 4 ⟨500, 501, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_155 :
    m9t10y_00_evBoxOk 4 ⟨501, 502, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_156 :
    m9t10y_00_evBoxOk 4 ⟨502, 503, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_157 :
    m9t10y_00_evBoxOk 4 ⟨503, 504, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_158 :
    m9t10y_00_evBoxOk 4 ⟨504, 505, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_159 :
    m9t10y_00_evBoxOk 4 ⟨505, 506, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_160 :
    m9t10y_00_evBoxOk 4 ⟨506, 507, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_161 :
    m9t10y_00_evBoxOk 4 ⟨507, 508, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_162 :
    m9t10y_00_evBoxOk 4 ⟨508, 509, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_163 :
    m9t10y_00_evBoxOk 4 ⟨509, 510, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_164 :
    m9t10y_00_evBoxOk 4 ⟨510, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_165 :
    m9t10y_00_evBoxOk 4 ⟨511, 512, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_166 :
    m9t10y_00_evBoxOk 4 ⟨512, 513, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_167 :
    m9t10y_00_evBoxOk 4 ⟨513, 514, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_168 :
    m9t10y_00_evBoxOk 4 ⟨514, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_169 :
    m9t10y_00_evBoxOk 4 ⟨515, 516, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_170 :
    m9t10y_00_evBoxOk 4 ⟨516, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_171 :
    m9t10y_00_evBoxOk 4 ⟨517, 518, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_172 :
    m9t10y_00_evBoxOk 4 ⟨518, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_173 :
    m9t10y_00_evBoxOk 4 ⟨519, 520, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_174 :
    m9t10y_00_evBoxOk 4 ⟨520, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_175 :
    m9t10y_00_evBoxOk 4 ⟨521, 522, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_176 :
    m9t10y_00_evBoxOk 4 ⟨522, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_177 :
    m9t10y_00_evBoxOk 4 ⟨523, 524, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_178 :
    m9t10y_00_evBoxOk 4 ⟨524, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_179 :
    m9t10y_00_evBoxOk 4 ⟨525, 526, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_180 :
    m9t10y_00_evBoxOk 4 ⟨526, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_181 :
    m9t10y_00_evBoxOk 4 ⟨527, 528, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_182 :
    m9t10y_00_evBoxOk 4 ⟨528, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_183 :
    m9t10y_00_evBoxOk 4 ⟨529, 531, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_184 :
    m9t10y_00_evBoxOk 4 ⟨531, 533, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_185 :
    m9t10y_00_evBoxOk 4 ⟨533, 535, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_186 :
    m9t10y_00_evBoxOk 4 ⟨535, 537, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_187 :
    m9t10y_00_evBoxOk 4 ⟨537, 539, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_188 :
    m9t10y_00_evBoxOk 4 ⟨539, 541, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_189 :
    m9t10y_00_evBoxOk 4 ⟨541, 543, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_190 :
    m9t10y_00_evBoxOk 4 ⟨543, 545, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_191 :
    m9t10y_00_evBoxOk 4 ⟨545, 547, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_192 :
    m9t10y_00_evBoxOk 4 ⟨547, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_193 :
    m9t10y_00_evBoxOk 4 ⟨549, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_194 :
    m9t10y_00_evBoxOk 4 ⟨551, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_195 :
    m9t10y_00_evBoxOk 4 ⟨553, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_196 :
    m9t10y_00_evBoxOk 4 ⟨555, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_197 :
    m9t10y_00_evBoxOk 4 ⟨557, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_198 :
    m9t10y_00_evBoxOk 4 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_199 :
    m9t10y_00_evBoxOk 4 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_200 :
    m9t10y_00_evBoxOk 4 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_201 :
    m9t10y_00_evBoxOk 4 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_202 :
    m9t10y_00_evBoxOk 4 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_203 :
    m9t10y_00_evBoxOk 4 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_204 :
    m9t10y_00_evBoxOk 4 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_205 :
    m9t10y_00_evBoxOk 4 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_206 :
    m9t10y_00_evBoxOk 4 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_207 :
    m9t10y_00_evBoxOk 4 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_208 :
    m9t10y_00_evBoxOk 4 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_209 :
    m9t10y_00_evBoxOk 4 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_210 :
    m9t10y_00_evBoxOk 4 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_211 :
    m9t10y_00_evBoxOk 4 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_212 :
    m9t10y_00_evBoxOk 4 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_213 :
    m9t10y_00_evBoxOk 4 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_214 :
    m9t10y_00_evBoxOk 4 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_215 :
    m9t10y_00_evBoxOk 4 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_216 :
    m9t10y_00_evBoxOk 4 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_217 :
    m9t10y_00_evBoxOk 4 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_218 :
    m9t10y_00_evBoxOk 4 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_219 :
    m9t10y_00_evBoxOk 4 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_220 :
    m9t10y_00_evBoxOk 4 ⟨603, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_221 :
    m9t10y_00_evBoxOk 4 ⟨605, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_222 :
    m9t10y_00_evBoxOk 4 ⟨607, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_223 :
    m9t10y_00_evBoxOk 4 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_224 :
    m9t10y_00_evBoxOk 4 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_225 :
    m9t10y_00_evBoxOk 4 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_226 :
    m9t10y_00_evBoxOk 4 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_227 :
    m9t10y_00_evBoxOk 4 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_228 :
    m9t10y_00_evBoxOk 4 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_229 :
    m9t10y_00_evBoxOk 4 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_230 :
    m9t10y_00_evBoxOk 4 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_231 :
    m9t10y_00_evBoxOk 4 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_232 :
    m9t10y_00_evBoxOk 4 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_233 :
    m9t10y_00_evBoxOk 4 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_234 :
    m9t10y_00_evBoxOk 4 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_235 :
    m9t10y_00_evBoxOk 4 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_236 :
    m9t10y_00_evBoxOk 4 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_237 :
    m9t10y_00_evBoxOk 4 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_238 :
    m9t10y_00_evBoxOk 4 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_239 :
    m9t10y_00_evBoxOk 4 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_240 :
    m9t10y_00_evBoxOk 4 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_241 :
    m9t10y_00_evBoxOk 4 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_242 :
    m9t10y_00_evBoxOk 4 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_243 :
    m9t10y_00_evBoxOk 4 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_244 :
    m9t10y_00_evBoxOk 4 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_245 :
    m9t10y_00_evBoxOk 4 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_246 :
    m9t10y_00_evBoxOk 4 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_247 :
    m9t10y_00_evBoxOk 4 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_248 :
    m9t10y_00_evBoxOk 4 ⟨659, 661, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_249 :
    m9t10y_00_evBoxOk 4 ⟨661, 663, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_250 :
    m9t10y_00_evBoxOk 4 ⟨663, 665, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_251 :
    m9t10y_00_evBoxOk 4 ⟨665, 667, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_252 :
    m9t10y_00_evBoxOk 4 ⟨667, 669, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_253 :
    m9t10y_00_evBoxOk 4 ⟨669, 671, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_254 :
    m9t10y_00_evBoxOk 4 ⟨671, 673, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_255 :
    m9t10y_00_evBoxOk 4 ⟨673, 675, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_256 :
    m9t10y_00_evBoxOk 4 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_257 :
    m9t10y_00_evBoxOk 4 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_258 :
    m9t10y_00_evBoxOk 4 ⟨679, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_259 :
    m9t10y_00_evBoxOk 4 ⟨681, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_260 :
    m9t10y_00_evBoxOk 4 ⟨683, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_261 :
    m9t10y_00_evBoxOk 4 ⟨685, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_262 :
    m9t10y_00_evBoxOk 4 ⟨687, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_263 :
    m9t10y_00_evBoxOk 4 ⟨689, 691, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_264 :
    m9t10y_00_evBoxOk 4 ⟨691, 693, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_265 :
    m9t10y_00_evBoxOk 4 ⟨693, 695, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_266 :
    m9t10y_00_evBoxOk 4 ⟨695, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_267 :
    m9t10y_00_evBoxOk 4 ⟨697, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_268 :
    m9t10y_00_evBoxOk 4 ⟨699, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_269 :
    m9t10y_00_evBoxOk 4 ⟨701, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_270 :
    m9t10y_00_evBoxOk 4 ⟨703, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_271 :
    m9t10y_00_evBoxOk 4 ⟨705, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_272 :
    m9t10y_00_evBoxOk 4 ⟨707, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_273 :
    m9t10y_00_evBoxOk 4 ⟨709, 711, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_274 :
    m9t10y_00_evBoxOk 4 ⟨711, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_275 :
    m9t10y_00_evBoxOk 4 ⟨713, 715, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_276 :
    m9t10y_00_evBoxOk 4 ⟨715, 717, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_277 :
    m9t10y_00_evBoxOk 4 ⟨717, 719, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_278 :
    m9t10y_00_evBoxOk 4 ⟨719, 721, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_279 :
    m9t10y_00_evBoxOk 4 ⟨721, 725, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_280 :
    m9t10y_00_evBoxOk 4 ⟨725, 729, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_281 :
    m9t10y_00_evBoxOk 4 ⟨729, 733, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_282 :
    m9t10y_00_evBoxOk 4 ⟨733, 737, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_283 :
    m9t10y_00_evBoxOk 4 ⟨737, 741, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_284 :
    m9t10y_00_evBoxOk 4 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_285 :
    m9t10y_00_evBoxOk 4 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_286 :
    m9t10y_00_evBoxOk 4 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_287 :
    m9t10y_00_evBoxOk 4 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_288 :
    m9t10y_00_evBoxOk 4 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_289 :
    m9t10y_00_evBoxOk 4 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_290 :
    m9t10y_00_evBoxOk 4 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_291 :
    m9t10y_00_evBoxOk 4 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_292 :
    m9t10y_00_evBoxOk 4 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_293 :
    m9t10y_00_evBoxOk 4 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_294 :
    m9t10y_00_evBoxOk 4 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_295 :
    m9t10y_00_evBoxOk 4 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_296 :
    m9t10y_00_evBoxOk 4 ⟨789, 797, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_297 :
    m9t10y_00_evBoxOk 4 ⟨797, 805, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_298 :
    m9t10y_00_evBoxOk 4 ⟨805, 813, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_299 :
    m9t10y_00_evBoxOk 4 ⟨813, 821, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_300 :
    m9t10y_00_evBoxOk 4 ⟨821, 829, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_301 :
    m9t10y_00_evBoxOk 4 ⟨829, 837, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_302 :
    m9t10y_00_evBoxOk 4 ⟨837, 845, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_303 :
    m9t10y_00_evBoxOk 4 ⟨845, 853, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_304 :
    m9t10y_00_evBoxOk 4 ⟨853, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_305 :
    m9t10y_00_evBoxOk 4 ⟨861, 869, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_306 :
    m9t10y_00_evBoxOk 4 ⟨869, 877, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_307 :
    m9t10y_00_evBoxOk 4 ⟨877, 885, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_308 :
    m9t10y_00_evBoxOk 4 ⟨885, 893, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_309 :
    m9t10y_00_evBoxOk 4 ⟨893, 901, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_310 :
    m9t10y_00_evBoxOk 4 ⟨901, 909, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_311 :
    m9t10y_00_evBoxOk 4 ⟨909, 917, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_312 :
    m9t10y_00_evBoxOk 4 ⟨917, 933, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_313 :
    m9t10y_00_evBoxOk 4 ⟨933, 949, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_314 :
    m9t10y_00_evBoxOk 4 ⟨949, 965, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_315 :
    m9t10y_00_evBoxOk 4 ⟨965, 981, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_316 :
    m9t10y_00_evBoxOk 4 ⟨981, 997, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_317 :
    m9t10y_00_evBoxOk 4 ⟨997, 1013, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_318 :
    m9t10y_00_evBoxOk 4 ⟨1013, 1029, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_319 :
    m9t10y_00_evBoxOk 4 ⟨1029, 1045, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_320 :
    m9t10y_00_evBoxOk 4 ⟨1045, 1061, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_321 :
    m9t10y_00_evBoxOk 4 ⟨1061, 1077, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_322 :
    m9t10y_00_evBoxOk 4 ⟨1077, 1093, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_323 :
    m9t10y_00_evBoxOk 4 ⟨1093, 1109, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_324 :
    m9t10y_00_evBoxOk 4 ⟨1109, 1125, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_325 :
    m9t10y_00_evBoxOk 4 ⟨1125, 1141, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_326 :
    m9t10y_00_evBoxOk 4 ⟨1141, 1157, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_327 :
    m9t10y_00_evBoxOk 4 ⟨1157, 1173, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_328 :
    m9t10y_00_evBoxOk 4 ⟨1173, 1189, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_329 :
    m9t10y_00_evBoxOk 4 ⟨1189, 1221, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_330 :
    m9t10y_00_evBoxOk 4 ⟨1221, 1253, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_331 :
    m9t10y_00_evBoxOk 4 ⟨1253, 1285, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_332 :
    m9t10y_00_evBoxOk 4 ⟨1285, 1317, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_333 :
    m9t10y_00_evBoxOk 4 ⟨1317, 1349, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_334 :
    m9t10y_00_evBoxOk 4 ⟨1349, 1381, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_335 :
    m9t10y_00_evBoxOk 4 ⟨1381, 1413, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_336 :
    m9t10y_00_evBoxOk 4 ⟨1413, 1445, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_337 :
    m9t10y_00_evBoxOk 4 ⟨1445, 1477, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_338 :
    m9t10y_00_evBoxOk 4 ⟨1477, 1509, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_339 :
    m9t10y_00_evBoxOk 4 ⟨1509, 1541, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_340 :
    m9t10y_00_evBoxOk 4 ⟨1541, 1573, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_341 :
    m9t10y_00_evBoxOk 4 ⟨1573, 1605, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_342 :
    m9t10y_00_evBoxOk 4 ⟨1605, 1637, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_343 :
    m9t10y_00_evBoxOk 4 ⟨1637, 1669, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_344 :
    m9t10y_00_evBoxOk 4 ⟨1669, 1701, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_345 :
    m9t10y_00_evBoxOk 4 ⟨1701, 1733, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_346 :
    m9t10y_00_evBoxOk 4 ⟨1733, 1765, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_347 :
    m9t10y_00_evBoxOk 4 ⟨1765, 1829, 64, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_348 :
    m9t10y_00_evBoxOk 4 ⟨1829, 1893, 64, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_349 :
    m9t10y_00_evBoxOk 4 ⟨1893, 1957, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_350 :
    m9t10y_00_evBoxOk 4 ⟨1957, 2021, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_351 :
    m9t10y_00_evBoxOk 4 ⟨2021, 2085, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_352 :
    m9t10y_00_evBoxOk 4 ⟨2085, 2149, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_353 :
    m9t10y_00_evBoxOk 4 ⟨2149, 2213, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_354 :
    m9t10y_00_evBoxOk 4 ⟨2213, 2277, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_355 :
    m9t10y_00_evBoxOk 4 ⟨2277, 2341, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_356 :
    m9t10y_00_evBoxOk 4 ⟨2341, 2405, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_357 :
    m9t10y_00_evBoxOk 4 ⟨2405, 2469, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_358 :
    m9t10y_00_evBoxOk 4 ⟨2469, 2533, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_359 :
    m9t10y_00_evBoxOk 4 ⟨2533, 2597, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_360 :
    m9t10y_00_evBoxOk 4 ⟨2597, 2661, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_361 :
    m9t10y_00_evBoxOk 4 ⟨2661, 2725, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_362 :
    m9t10y_00_evBoxOk 4 ⟨2725, 2789, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_363 :
    m9t10y_00_evBoxOk 4 ⟨2789, 2853, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_364 :
    m9t10y_00_evBoxOk 4 ⟨2853, 2917, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_365 :
    m9t10y_00_evBoxOk 4 ⟨2917, 2981, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_366 :
    m9t10y_00_evBoxOk 4 ⟨2981, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t10y_00_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      841 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      5 1 (m9t10y_00_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_59 <|
  hr
private theorem m9t10y_00_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      466 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      841 128 (m9t10y_00_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_119 <|
  hr
private theorem m9t10y_00_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      526 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      466 64 (m9t10y_00_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_179 <|
  hr
private theorem m9t10y_00_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      643 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      526 64 (m9t10y_00_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_239 <|
  hr
private theorem m9t10y_00_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      821 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      643 64 (m9t10y_00_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_299 <|
  hr
private theorem m9t10y_00_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      2597 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      821 64 (m9t10y_00_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_359 <|
  hr
private theorem m9t10y_00_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      2597 64 m9t10y_00_ev4_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10y_00_ev4_366 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t10y_00_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10y_00_m11 m9t10y_00_m12 m9t10y_00_m22
      m9t10y_00_m11Col m9t10y_00_m12Col m9t10y_00_m22Col
      m9t10y_00_hsI m9t10y_00_hσI m9t10y_00_heI
      4 48 1
      5 1 m9t10y_00_ev4_boxes = true :=
  m9t10y_00_ev4_ok_s0 <|
  m9t10y_00_ev4_ok_s1 <|
  m9t10y_00_ev4_ok_s2 <|
  m9t10y_00_ev4_ok_s3 <|
  m9t10y_00_ev4_ok_s4 <|
  m9t10y_00_ev4_ok_s5 <|
  m9t10y_00_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
