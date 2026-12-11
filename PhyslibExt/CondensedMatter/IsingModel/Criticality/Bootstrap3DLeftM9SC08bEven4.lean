/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC08bCore

/-!
# Mixed Even Chunk 4 for `[0.5165,0.517]x[1.378,1.3785]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9sc_08b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_08b_ev8_0 :
    m9sc_08b_evBoxOk 8 ⟨1152, 1153, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_1 :
    m9sc_08b_evBoxOk 8 ⟨1153, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_2 :
    m9sc_08b_evBoxOk 8 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_3 :
    m9sc_08b_evBoxOk 8 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_4 :
    m9sc_08b_evBoxOk 8 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_5 :
    m9sc_08b_evBoxOk 8 ⟨1167, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_6 :
    m9sc_08b_evBoxOk 8 ⟨1169, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_7 :
    m9sc_08b_evBoxOk 8 ⟨1171, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_8 :
    m9sc_08b_evBoxOk 8 ⟨1173, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_9 :
    m9sc_08b_evBoxOk 8 ⟨1175, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_10 :
    m9sc_08b_evBoxOk 8 ⟨1177, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_11 :
    m9sc_08b_evBoxOk 8 ⟨1179, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_12 :
    m9sc_08b_evBoxOk 8 ⟨1181, 1183, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_13 :
    m9sc_08b_evBoxOk 8 ⟨1183, 1185, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_14 :
    m9sc_08b_evBoxOk 8 ⟨1185, 1186, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_15 :
    m9sc_08b_evBoxOk 8 ⟨1186, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_16 :
    m9sc_08b_evBoxOk 8 ⟨1187, 1188, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_17 :
    m9sc_08b_evBoxOk 8 ⟨1188, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_18 :
    m9sc_08b_evBoxOk 8 ⟨1189, 1190, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_19 :
    m9sc_08b_evBoxOk 8 ⟨1190, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_20 :
    m9sc_08b_evBoxOk 8 ⟨1191, 1192, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_21 :
    m9sc_08b_evBoxOk 8 ⟨596, 597, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_22 :
    m9sc_08b_evBoxOk 8 ⟨597, 598, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_23 :
    m9sc_08b_evBoxOk 8 ⟨598, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_24 :
    m9sc_08b_evBoxOk 8 ⟨599, 600, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_25 :
    m9sc_08b_evBoxOk 8 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_26 :
    m9sc_08b_evBoxOk 8 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_27 :
    m9sc_08b_evBoxOk 8 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_28 :
    m9sc_08b_evBoxOk 8 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_29 :
    m9sc_08b_evBoxOk 8 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_30 :
    m9sc_08b_evBoxOk 8 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_31 :
    m9sc_08b_evBoxOk 8 ⟨303, 304, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_32 :
    m9sc_08b_evBoxOk 8 ⟨304, 305, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_33 :
    m9sc_08b_evBoxOk 8 ⟨305, 306, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_34 :
    m9sc_08b_evBoxOk 8 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_35 :
    m9sc_08b_evBoxOk 8 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_36 :
    m9sc_08b_evBoxOk 8 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_37 :
    m9sc_08b_evBoxOk 8 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_38 :
    m9sc_08b_evBoxOk 8 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_39 :
    m9sc_08b_evBoxOk 8 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_40 :
    m9sc_08b_evBoxOk 8 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_41 :
    m9sc_08b_evBoxOk 8 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_42 :
    m9sc_08b_evBoxOk 8 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_43 :
    m9sc_08b_evBoxOk 8 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_44 :
    m9sc_08b_evBoxOk 8 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_45 :
    m9sc_08b_evBoxOk 8 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_46 :
    m9sc_08b_evBoxOk 8 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_47 :
    m9sc_08b_evBoxOk 8 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_48 :
    m9sc_08b_evBoxOk 8 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_49 :
    m9sc_08b_evBoxOk 8 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_50 :
    m9sc_08b_evBoxOk 8 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_51 :
    m9sc_08b_evBoxOk 8 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_52 :
    m9sc_08b_evBoxOk 8 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_53 :
    m9sc_08b_evBoxOk 8 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_54 :
    m9sc_08b_evBoxOk 8 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_55 :
    m9sc_08b_evBoxOk 8 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_56 :
    m9sc_08b_evBoxOk 8 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_57 :
    m9sc_08b_evBoxOk 8 ⟨329, 330, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_58 :
    m9sc_08b_evBoxOk 8 ⟨330, 331, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_59 :
    m9sc_08b_evBoxOk 8 ⟨662, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_60 :
    m9sc_08b_evBoxOk 8 ⟨663, 664, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_61 :
    m9sc_08b_evBoxOk 8 ⟨664, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_62 :
    m9sc_08b_evBoxOk 8 ⟨665, 666, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_63 :
    m9sc_08b_evBoxOk 8 ⟨666, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_64 :
    m9sc_08b_evBoxOk 8 ⟨667, 668, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_65 :
    m9sc_08b_evBoxOk 8 ⟨668, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_66 :
    m9sc_08b_evBoxOk 8 ⟨669, 670, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_67 :
    m9sc_08b_evBoxOk 8 ⟨670, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_68 :
    m9sc_08b_evBoxOk 8 ⟨671, 672, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_69 :
    m9sc_08b_evBoxOk 8 ⟨672, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_70 :
    m9sc_08b_evBoxOk 8 ⟨673, 674, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_71 :
    m9sc_08b_evBoxOk 8 ⟨674, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_72 :
    m9sc_08b_evBoxOk 8 ⟨675, 676, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_73 :
    m9sc_08b_evBoxOk 8 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_74 :
    m9sc_08b_evBoxOk 8 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_75 :
    m9sc_08b_evBoxOk 8 ⟨678, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_76 :
    m9sc_08b_evBoxOk 8 ⟨679, 680, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_77 :
    m9sc_08b_evBoxOk 8 ⟨680, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_78 :
    m9sc_08b_evBoxOk 8 ⟨681, 682, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_79 :
    m9sc_08b_evBoxOk 8 ⟨682, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_80 :
    m9sc_08b_evBoxOk 8 ⟨683, 684, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_81 :
    m9sc_08b_evBoxOk 8 ⟨684, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_82 :
    m9sc_08b_evBoxOk 8 ⟨685, 686, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_83 :
    m9sc_08b_evBoxOk 8 ⟨686, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_84 :
    m9sc_08b_evBoxOk 8 ⟨687, 689, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_85 :
    m9sc_08b_evBoxOk 8 ⟨689, 691, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_86 :
    m9sc_08b_evBoxOk 8 ⟨691, 693, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_87 :
    m9sc_08b_evBoxOk 8 ⟨693, 695, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_88 :
    m9sc_08b_evBoxOk 8 ⟨695, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_89 :
    m9sc_08b_evBoxOk 8 ⟨697, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_90 :
    m9sc_08b_evBoxOk 8 ⟨699, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_91 :
    m9sc_08b_evBoxOk 8 ⟨701, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_92 :
    m9sc_08b_evBoxOk 8 ⟨703, 705, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_93 :
    m9sc_08b_evBoxOk 8 ⟨705, 707, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_94 :
    m9sc_08b_evBoxOk 8 ⟨707, 709, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_95 :
    m9sc_08b_evBoxOk 8 ⟨709, 711, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_96 :
    m9sc_08b_evBoxOk 8 ⟨711, 713, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_97 :
    m9sc_08b_evBoxOk 8 ⟨713, 717, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_98 :
    m9sc_08b_evBoxOk 8 ⟨717, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_99 :
    m9sc_08b_evBoxOk 8 ⟨721, 725, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_100 :
    m9sc_08b_evBoxOk 8 ⟨725, 729, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_101 :
    m9sc_08b_evBoxOk 8 ⟨729, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_102 :
    m9sc_08b_evBoxOk 8 ⟨733, 737, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_103 :
    m9sc_08b_evBoxOk 8 ⟨737, 741, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_104 :
    m9sc_08b_evBoxOk 8 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_105 :
    m9sc_08b_evBoxOk 8 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_106 :
    m9sc_08b_evBoxOk 8 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_107 :
    m9sc_08b_evBoxOk 8 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_108 :
    m9sc_08b_evBoxOk 8 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_109 :
    m9sc_08b_evBoxOk 8 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_110 :
    m9sc_08b_evBoxOk 8 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_111 :
    m9sc_08b_evBoxOk 8 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_112 :
    m9sc_08b_evBoxOk 8 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_113 :
    m9sc_08b_evBoxOk 8 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_114 :
    m9sc_08b_evBoxOk 8 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_115 :
    m9sc_08b_evBoxOk 8 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_116 :
    m9sc_08b_evBoxOk 8 ⟨789, 797, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_117 :
    m9sc_08b_evBoxOk 8 ⟨797, 805, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_118 :
    m9sc_08b_evBoxOk 8 ⟨805, 813, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_119 :
    m9sc_08b_evBoxOk 8 ⟨813, 821, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_120 :
    m9sc_08b_evBoxOk 8 ⟨821, 829, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_121 :
    m9sc_08b_evBoxOk 8 ⟨829, 837, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_122 :
    m9sc_08b_evBoxOk 8 ⟨837, 845, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_123 :
    m9sc_08b_evBoxOk 8 ⟨845, 853, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_124 :
    m9sc_08b_evBoxOk 8 ⟨853, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_125 :
    m9sc_08b_evBoxOk 8 ⟨861, 869, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_126 :
    m9sc_08b_evBoxOk 8 ⟨869, 877, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_127 :
    m9sc_08b_evBoxOk 8 ⟨877, 885, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_128 :
    m9sc_08b_evBoxOk 8 ⟨885, 893, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_129 :
    m9sc_08b_evBoxOk 8 ⟨893, 901, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_130 :
    m9sc_08b_evBoxOk 8 ⟨901, 909, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_131 :
    m9sc_08b_evBoxOk 8 ⟨909, 917, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_132 :
    m9sc_08b_evBoxOk 8 ⟨917, 925, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_133 :
    m9sc_08b_evBoxOk 8 ⟨925, 933, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_134 :
    m9sc_08b_evBoxOk 8 ⟨933, 941, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_135 :
    m9sc_08b_evBoxOk 8 ⟨941, 949, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_136 :
    m9sc_08b_evBoxOk 8 ⟨949, 957, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_137 :
    m9sc_08b_evBoxOk 8 ⟨957, 965, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_138 :
    m9sc_08b_evBoxOk 8 ⟨965, 973, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_139 :
    m9sc_08b_evBoxOk 8 ⟨973, 981, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_140 :
    m9sc_08b_evBoxOk 8 ⟨981, 989, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_141 :
    m9sc_08b_evBoxOk 8 ⟨989, 997, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_142 :
    m9sc_08b_evBoxOk 8 ⟨997, 1005, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_143 :
    m9sc_08b_evBoxOk 8 ⟨1005, 1013, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_144 :
    m9sc_08b_evBoxOk 8 ⟨1013, 1021, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_145 :
    m9sc_08b_evBoxOk 8 ⟨1021, 1029, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_146 :
    m9sc_08b_evBoxOk 8 ⟨1029, 1037, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_147 :
    m9sc_08b_evBoxOk 8 ⟨1037, 1045, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_148 :
    m9sc_08b_evBoxOk 8 ⟨1045, 1061, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_149 :
    m9sc_08b_evBoxOk 8 ⟨1061, 1077, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_150 :
    m9sc_08b_evBoxOk 8 ⟨1077, 1093, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_151 :
    m9sc_08b_evBoxOk 8 ⟨1093, 1109, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_152 :
    m9sc_08b_evBoxOk 8 ⟨1109, 1125, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_153 :
    m9sc_08b_evBoxOk 8 ⟨1125, 1141, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_154 :
    m9sc_08b_evBoxOk 8 ⟨1141, 1157, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_155 :
    m9sc_08b_evBoxOk 8 ⟨1157, 1173, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_156 :
    m9sc_08b_evBoxOk 8 ⟨1173, 1189, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_157 :
    m9sc_08b_evBoxOk 8 ⟨1189, 1205, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_158 :
    m9sc_08b_evBoxOk 8 ⟨1205, 1221, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_159 :
    m9sc_08b_evBoxOk 8 ⟨1221, 1237, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_160 :
    m9sc_08b_evBoxOk 8 ⟨1237, 1253, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_161 :
    m9sc_08b_evBoxOk 8 ⟨1253, 1269, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_162 :
    m9sc_08b_evBoxOk 8 ⟨1269, 1285, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_163 :
    m9sc_08b_evBoxOk 8 ⟨1285, 1301, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_164 :
    m9sc_08b_evBoxOk 8 ⟨1301, 1317, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_165 :
    m9sc_08b_evBoxOk 8 ⟨1317, 1333, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_166 :
    m9sc_08b_evBoxOk 8 ⟨1333, 1349, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_167 :
    m9sc_08b_evBoxOk 8 ⟨1349, 1365, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_168 :
    m9sc_08b_evBoxOk 8 ⟨1365, 1381, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_169 :
    m9sc_08b_evBoxOk 8 ⟨1381, 1397, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_170 :
    m9sc_08b_evBoxOk 8 ⟨1397, 1413, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_171 :
    m9sc_08b_evBoxOk 8 ⟨1413, 1429, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_172 :
    m9sc_08b_evBoxOk 8 ⟨1429, 1445, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_173 :
    m9sc_08b_evBoxOk 8 ⟨1445, 1461, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_174 :
    m9sc_08b_evBoxOk 8 ⟨1461, 1493, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_175 :
    m9sc_08b_evBoxOk 8 ⟨1493, 1525, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_176 :
    m9sc_08b_evBoxOk 8 ⟨1525, 1557, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_177 :
    m9sc_08b_evBoxOk 8 ⟨1557, 1589, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_178 :
    m9sc_08b_evBoxOk 8 ⟨1589, 1621, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_179 :
    m9sc_08b_evBoxOk 8 ⟨1621, 1653, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_180 :
    m9sc_08b_evBoxOk 8 ⟨1653, 1685, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_181 :
    m9sc_08b_evBoxOk 8 ⟨1685, 1717, 64, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_182 :
    m9sc_08b_evBoxOk 8 ⟨1717, 1749, 64, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_183 :
    m9sc_08b_evBoxOk 8 ⟨1749, 1781, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_184 :
    m9sc_08b_evBoxOk 8 ⟨1781, 1813, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_185 :
    m9sc_08b_evBoxOk 8 ⟨1813, 1845, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_186 :
    m9sc_08b_evBoxOk 8 ⟨1845, 1877, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_187 :
    m9sc_08b_evBoxOk 8 ⟨1877, 1909, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_188 :
    m9sc_08b_evBoxOk 8 ⟨1909, 1941, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_189 :
    m9sc_08b_evBoxOk 8 ⟨1941, 1973, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_190 :
    m9sc_08b_evBoxOk 8 ⟨1973, 2005, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_191 :
    m9sc_08b_evBoxOk 8 ⟨2005, 2037, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_192 :
    m9sc_08b_evBoxOk 8 ⟨2037, 2069, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_193 :
    m9sc_08b_evBoxOk 8 ⟨2069, 2101, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_194 :
    m9sc_08b_evBoxOk 8 ⟨2101, 2133, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_195 :
    m9sc_08b_evBoxOk 8 ⟨2133, 2165, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_196 :
    m9sc_08b_evBoxOk 8 ⟨2165, 2197, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_197 :
    m9sc_08b_evBoxOk 8 ⟨2197, 2261, 64, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_198 :
    m9sc_08b_evBoxOk 8 ⟨2261, 2325, 64, 7, 5, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_199 :
    m9sc_08b_evBoxOk 8 ⟨2325, 2389, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_200 :
    m9sc_08b_evBoxOk 8 ⟨2389, 2453, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_201 :
    m9sc_08b_evBoxOk 8 ⟨2453, 2517, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_202 :
    m9sc_08b_evBoxOk 8 ⟨2517, 2581, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_203 :
    m9sc_08b_evBoxOk 8 ⟨2581, 2645, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_204 :
    m9sc_08b_evBoxOk 8 ⟨2645, 2709, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_205 :
    m9sc_08b_evBoxOk 8 ⟨2709, 2773, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_206 :
    m9sc_08b_evBoxOk 8 ⟨2773, 2837, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_207 :
    m9sc_08b_evBoxOk 8 ⟨2837, 2901, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_208 :
    m9sc_08b_evBoxOk 8 ⟨2901, 2965, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_209 :
    m9sc_08b_evBoxOk 8 ⟨5930, 6037, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_210 :
    m9sc_08b_evBoxOk 8 ⟨6037, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      8 48 1
      663 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      8 48 1
      9 1 (m9sc_08b_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_59 <|
  hr
private theorem m9sc_08b_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      8 48 1
      821 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      8 48 1
      663 64 (m9sc_08b_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_119 <|
  hr
private theorem m9sc_08b_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      8 48 1
      1653 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      8 48 1
      821 64 (m9sc_08b_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_179 <|
  hr
private theorem m9sc_08b_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      8 48 1
      1653 64 m9sc_08b_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev8_210 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9sc_08b_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      8 48 1
      9 1 m9sc_08b_ev8_boxes = true :=
  m9sc_08b_ev8_ok_s0 <|
  m9sc_08b_ev8_ok_s1 <|
  m9sc_08b_ev8_ok_s2 <|
  m9sc_08b_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
