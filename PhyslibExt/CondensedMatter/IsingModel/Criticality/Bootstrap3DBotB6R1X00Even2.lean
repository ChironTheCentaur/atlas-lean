/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R1X00Core

/-!
# Mixed Even Chunk 2 for `[0.51735,0.5177]x[1.397,1.39725]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6r1x_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1x_00_ev4_0 :
    b6r1x_00_evBoxOk 4 ⟨1280, 1281, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_1 :
    b6r1x_00_evBoxOk 4 ⟨1281, 1282, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_2 :
    b6r1x_00_evBoxOk 4 ⟨641, 642, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_3 :
    b6r1x_00_evBoxOk 4 ⟨642, 643, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_4 :
    b6r1x_00_evBoxOk 4 ⟨643, 644, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_5 :
    b6r1x_00_evBoxOk 4 ⟨644, 645, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_6 :
    b6r1x_00_evBoxOk 4 ⟨645, 646, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_7 :
    b6r1x_00_evBoxOk 4 ⟨1292, 1293, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_8 :
    b6r1x_00_evBoxOk 4 ⟨1293, 1294, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_9 :
    b6r1x_00_evBoxOk 4 ⟨1294, 1295, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_10 :
    b6r1x_00_evBoxOk 4 ⟨1295, 1296, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_11 :
    b6r1x_00_evBoxOk 4 ⟨1296, 1297, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_12 :
    b6r1x_00_evBoxOk 4 ⟨1297, 1298, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_13 :
    b6r1x_00_evBoxOk 4 ⟨1298, 1299, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_14 :
    b6r1x_00_evBoxOk 4 ⟨1299, 1300, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_15 :
    b6r1x_00_evBoxOk 4 ⟨1300, 1301, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_16 :
    b6r1x_00_evBoxOk 4 ⟨1301, 1302, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_17 :
    b6r1x_00_evBoxOk 4 ⟨1302, 1303, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_18 :
    b6r1x_00_evBoxOk 4 ⟨1303, 1304, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_19 :
    b6r1x_00_evBoxOk 4 ⟨652, 653, 128, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_20 :
    b6r1x_00_evBoxOk 4 ⟨653, 654, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_21 :
    b6r1x_00_evBoxOk 4 ⟨654, 655, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_22 :
    b6r1x_00_evBoxOk 4 ⟨655, 656, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_23 :
    b6r1x_00_evBoxOk 4 ⟨656, 657, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_24 :
    b6r1x_00_evBoxOk 4 ⟨657, 658, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_25 :
    b6r1x_00_evBoxOk 4 ⟨658, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_26 :
    b6r1x_00_evBoxOk 4 ⟨659, 661, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_27 :
    b6r1x_00_evBoxOk 4 ⟨661, 663, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_28 :
    b6r1x_00_evBoxOk 4 ⟨663, 665, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_29 :
    b6r1x_00_evBoxOk 4 ⟨665, 667, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_30 :
    b6r1x_00_evBoxOk 4 ⟨667, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_31 :
    b6r1x_00_evBoxOk 4 ⟨669, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_32 :
    b6r1x_00_evBoxOk 4 ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_33 :
    b6r1x_00_evBoxOk 4 ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_34 :
    b6r1x_00_evBoxOk 4 ⟨675, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_35 :
    b6r1x_00_evBoxOk 4 ⟨677, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_36 :
    b6r1x_00_evBoxOk 4 ⟨679, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_37 :
    b6r1x_00_evBoxOk 4 ⟨681, 683, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_38 :
    b6r1x_00_evBoxOk 4 ⟨683, 685, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_39 :
    b6r1x_00_evBoxOk 4 ⟨685, 686, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_40 :
    b6r1x_00_evBoxOk 4 ⟨686, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_41 :
    b6r1x_00_evBoxOk 4 ⟨687, 688, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_42 :
    b6r1x_00_evBoxOk 4 ⟨688, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_43 :
    b6r1x_00_evBoxOk 4 ⟨689, 690, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_44 :
    b6r1x_00_evBoxOk 4 ⟨690, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_45 :
    b6r1x_00_evBoxOk 4 ⟨691, 692, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_46 :
    b6r1x_00_evBoxOk 4 ⟨692, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_47 :
    b6r1x_00_evBoxOk 4 ⟨693, 694, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_48 :
    b6r1x_00_evBoxOk 4 ⟨694, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_49 :
    b6r1x_00_evBoxOk 4 ⟨695, 696, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_50 :
    b6r1x_00_evBoxOk 4 ⟨696, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_51 :
    b6r1x_00_evBoxOk 4 ⟨697, 698, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_52 :
    b6r1x_00_evBoxOk 4 ⟨698, 699, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_53 :
    b6r1x_00_evBoxOk 4 ⟨699, 700, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_54 :
    b6r1x_00_evBoxOk 4 ⟨700, 701, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_55 :
    b6r1x_00_evBoxOk 4 ⟨701, 702, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_56 :
    b6r1x_00_evBoxOk 4 ⟨702, 703, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_57 :
    b6r1x_00_evBoxOk 4 ⟨703, 704, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_58 :
    b6r1x_00_evBoxOk 4 ⟨704, 705, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_59 :
    b6r1x_00_evBoxOk 4 ⟨705, 706, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_60 :
    b6r1x_00_evBoxOk 4 ⟨706, 707, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_61 :
    b6r1x_00_evBoxOk 4 ⟨707, 708, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_62 :
    b6r1x_00_evBoxOk 4 ⟨708, 709, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_63 :
    b6r1x_00_evBoxOk 4 ⟨709, 710, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_64 :
    b6r1x_00_evBoxOk 4 ⟨710, 711, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_65 :
    b6r1x_00_evBoxOk 4 ⟨711, 712, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_66 :
    b6r1x_00_evBoxOk 4 ⟨712, 713, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_67 :
    b6r1x_00_evBoxOk 4 ⟨713, 714, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_68 :
    b6r1x_00_evBoxOk 4 ⟨714, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_69 :
    b6r1x_00_evBoxOk 4 ⟨715, 716, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_70 :
    b6r1x_00_evBoxOk 4 ⟨716, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_71 :
    b6r1x_00_evBoxOk 4 ⟨717, 718, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_72 :
    b6r1x_00_evBoxOk 4 ⟨718, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_73 :
    b6r1x_00_evBoxOk 4 ⟨719, 720, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_74 :
    b6r1x_00_evBoxOk 4 ⟨720, 721, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_75 :
    b6r1x_00_evBoxOk 4 ⟨721, 722, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_76 :
    b6r1x_00_evBoxOk 4 ⟨722, 723, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_77 :
    b6r1x_00_evBoxOk 4 ⟨723, 724, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_78 :
    b6r1x_00_evBoxOk 4 ⟨724, 725, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_79 :
    b6r1x_00_evBoxOk 4 ⟨725, 726, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_80 :
    b6r1x_00_evBoxOk 4 ⟨363, 364, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_81 :
    b6r1x_00_evBoxOk 4 ⟨364, 365, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_82 :
    b6r1x_00_evBoxOk 4 ⟨365, 366, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_83 :
    b6r1x_00_evBoxOk 4 ⟨366, 367, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_84 :
    b6r1x_00_evBoxOk 4 ⟨367, 368, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_85 :
    b6r1x_00_evBoxOk 4 ⟨368, 369, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_86 :
    b6r1x_00_evBoxOk 4 ⟨369, 370, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_87 :
    b6r1x_00_evBoxOk 4 ⟨370, 371, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_88 :
    b6r1x_00_evBoxOk 4 ⟨371, 372, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_89 :
    b6r1x_00_evBoxOk 4 ⟨372, 373, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_90 :
    b6r1x_00_evBoxOk 4 ⟨373, 374, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_91 :
    b6r1x_00_evBoxOk 4 ⟨374, 375, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_92 :
    b6r1x_00_evBoxOk 4 ⟨375, 376, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_93 :
    b6r1x_00_evBoxOk 4 ⟨376, 377, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_94 :
    b6r1x_00_evBoxOk 4 ⟨377, 378, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_95 :
    b6r1x_00_evBoxOk 4 ⟨378, 379, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_96 :
    b6r1x_00_evBoxOk 4 ⟨379, 380, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_97 :
    b6r1x_00_evBoxOk 4 ⟨380, 381, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_98 :
    b6r1x_00_evBoxOk 4 ⟨381, 382, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_99 :
    b6r1x_00_evBoxOk 4 ⟨382, 383, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_100 :
    b6r1x_00_evBoxOk 4 ⟨383, 384, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_101 :
    b6r1x_00_evBoxOk 4 ⟨384, 385, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_102 :
    b6r1x_00_evBoxOk 4 ⟨385, 386, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_103 :
    b6r1x_00_evBoxOk 4 ⟨386, 387, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_104 :
    b6r1x_00_evBoxOk 4 ⟨387, 388, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_105 :
    b6r1x_00_evBoxOk 4 ⟨388, 389, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_106 :
    b6r1x_00_evBoxOk 4 ⟨389, 391, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_107 :
    b6r1x_00_evBoxOk 4 ⟨391, 393, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_108 :
    b6r1x_00_evBoxOk 4 ⟨393, 395, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_109 :
    b6r1x_00_evBoxOk 4 ⟨395, 397, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_110 :
    b6r1x_00_evBoxOk 4 ⟨397, 399, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_111 :
    b6r1x_00_evBoxOk 4 ⟨399, 401, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_112 :
    b6r1x_00_evBoxOk 4 ⟨401, 403, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_113 :
    b6r1x_00_evBoxOk 4 ⟨403, 405, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_114 :
    b6r1x_00_evBoxOk 4 ⟨405, 407, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_115 :
    b6r1x_00_evBoxOk 4 ⟨407, 409, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_116 :
    b6r1x_00_evBoxOk 4 ⟨409, 411, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_117 :
    b6r1x_00_evBoxOk 4 ⟨411, 413, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_118 :
    b6r1x_00_evBoxOk 4 ⟨413, 415, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_119 :
    b6r1x_00_evBoxOk 4 ⟨415, 417, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_120 :
    b6r1x_00_evBoxOk 4 ⟨417, 419, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_121 :
    b6r1x_00_evBoxOk 4 ⟨419, 421, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_122 :
    b6r1x_00_evBoxOk 4 ⟨421, 423, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_123 :
    b6r1x_00_evBoxOk 4 ⟨423, 425, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_124 :
    b6r1x_00_evBoxOk 4 ⟨425, 427, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_125 :
    b6r1x_00_evBoxOk 4 ⟨427, 429, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_126 :
    b6r1x_00_evBoxOk 4 ⟨429, 431, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_127 :
    b6r1x_00_evBoxOk 4 ⟨431, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_128 :
    b6r1x_00_evBoxOk 4 ⟨433, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_129 :
    b6r1x_00_evBoxOk 4 ⟨435, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_130 :
    b6r1x_00_evBoxOk 4 ⟨437, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_131 :
    b6r1x_00_evBoxOk 4 ⟨439, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_132 :
    b6r1x_00_evBoxOk 4 ⟨441, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_133 :
    b6r1x_00_evBoxOk 4 ⟨443, 445, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_134 :
    b6r1x_00_evBoxOk 4 ⟨445, 446, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_135 :
    b6r1x_00_evBoxOk 4 ⟨446, 447, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_136 :
    b6r1x_00_evBoxOk 4 ⟨447, 448, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_137 :
    b6r1x_00_evBoxOk 4 ⟨448, 449, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_138 :
    b6r1x_00_evBoxOk 4 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_139 :
    b6r1x_00_evBoxOk 4 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_140 :
    b6r1x_00_evBoxOk 4 ⟨451, 452, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_141 :
    b6r1x_00_evBoxOk 4 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_142 :
    b6r1x_00_evBoxOk 4 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_143 :
    b6r1x_00_evBoxOk 4 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_144 :
    b6r1x_00_evBoxOk 4 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_145 :
    b6r1x_00_evBoxOk 4 ⟨456, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_146 :
    b6r1x_00_evBoxOk 4 ⟨457, 458, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_147 :
    b6r1x_00_evBoxOk 4 ⟨458, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_148 :
    b6r1x_00_evBoxOk 4 ⟨459, 460, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_149 :
    b6r1x_00_evBoxOk 4 ⟨460, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_150 :
    b6r1x_00_evBoxOk 4 ⟨461, 462, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_151 :
    b6r1x_00_evBoxOk 4 ⟨462, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_152 :
    b6r1x_00_evBoxOk 4 ⟨463, 464, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_153 :
    b6r1x_00_evBoxOk 4 ⟨464, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_154 :
    b6r1x_00_evBoxOk 4 ⟨465, 466, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_155 :
    b6r1x_00_evBoxOk 4 ⟨466, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_156 :
    b6r1x_00_evBoxOk 4 ⟨467, 468, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_157 :
    b6r1x_00_evBoxOk 4 ⟨468, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_158 :
    b6r1x_00_evBoxOk 4 ⟨469, 470, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_159 :
    b6r1x_00_evBoxOk 4 ⟨470, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_160 :
    b6r1x_00_evBoxOk 4 ⟨471, 472, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_161 :
    b6r1x_00_evBoxOk 4 ⟨472, 473, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_162 :
    b6r1x_00_evBoxOk 4 ⟨473, 474, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_163 :
    b6r1x_00_evBoxOk 4 ⟨474, 475, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_164 :
    b6r1x_00_evBoxOk 4 ⟨475, 476, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_165 :
    b6r1x_00_evBoxOk 4 ⟨952, 953, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_166 :
    b6r1x_00_evBoxOk 4 ⟨953, 954, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_167 :
    b6r1x_00_evBoxOk 4 ⟨954, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_168 :
    b6r1x_00_evBoxOk 4 ⟨955, 956, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_169 :
    b6r1x_00_evBoxOk 4 ⟨956, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_170 :
    b6r1x_00_evBoxOk 4 ⟨957, 958, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_171 :
    b6r1x_00_evBoxOk 4 ⟨958, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_172 :
    b6r1x_00_evBoxOk 4 ⟨959, 960, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_173 :
    b6r1x_00_evBoxOk 4 ⟨960, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_174 :
    b6r1x_00_evBoxOk 4 ⟨961, 962, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_175 :
    b6r1x_00_evBoxOk 4 ⟨962, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_176 :
    b6r1x_00_evBoxOk 4 ⟨963, 964, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_177 :
    b6r1x_00_evBoxOk 4 ⟨964, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_178 :
    b6r1x_00_evBoxOk 4 ⟨965, 966, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_179 :
    b6r1x_00_evBoxOk 4 ⟨966, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_180 :
    b6r1x_00_evBoxOk 4 ⟨967, 968, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_181 :
    b6r1x_00_evBoxOk 4 ⟨968, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_182 :
    b6r1x_00_evBoxOk 4 ⟨969, 970, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_183 :
    b6r1x_00_evBoxOk 4 ⟨970, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_184 :
    b6r1x_00_evBoxOk 4 ⟨971, 972, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_185 :
    b6r1x_00_evBoxOk 4 ⟨972, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_186 :
    b6r1x_00_evBoxOk 4 ⟨973, 974, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_187 :
    b6r1x_00_evBoxOk 4 ⟨974, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_188 :
    b6r1x_00_evBoxOk 4 ⟨975, 976, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_189 :
    b6r1x_00_evBoxOk 4 ⟨976, 977, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_190 :
    b6r1x_00_evBoxOk 4 ⟨977, 978, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_191 :
    b6r1x_00_evBoxOk 4 ⟨978, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_192 :
    b6r1x_00_evBoxOk 4 ⟨979, 980, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_193 :
    b6r1x_00_evBoxOk 4 ⟨980, 981, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_194 :
    b6r1x_00_evBoxOk 4 ⟨981, 982, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_195 :
    b6r1x_00_evBoxOk 4 ⟨982, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_196 :
    b6r1x_00_evBoxOk 4 ⟨983, 984, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_197 :
    b6r1x_00_evBoxOk 4 ⟨984, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_198 :
    b6r1x_00_evBoxOk 4 ⟨985, 986, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_199 :
    b6r1x_00_evBoxOk 4 ⟨986, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_200 :
    b6r1x_00_evBoxOk 4 ⟨987, 988, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_201 :
    b6r1x_00_evBoxOk 4 ⟨988, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_202 :
    b6r1x_00_evBoxOk 4 ⟨989, 990, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_203 :
    b6r1x_00_evBoxOk 4 ⟨990, 991, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_204 :
    b6r1x_00_evBoxOk 4 ⟨991, 992, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_205 :
    b6r1x_00_evBoxOk 4 ⟨992, 993, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_206 :
    b6r1x_00_evBoxOk 4 ⟨993, 994, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_207 :
    b6r1x_00_evBoxOk 4 ⟨994, 995, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_208 :
    b6r1x_00_evBoxOk 4 ⟨995, 996, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_209 :
    b6r1x_00_evBoxOk 4 ⟨996, 997, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_210 :
    b6r1x_00_evBoxOk 4 ⟨997, 998, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_211 :
    b6r1x_00_evBoxOk 4 ⟨998, 999, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_212 :
    b6r1x_00_evBoxOk 4 ⟨999, 1000, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_213 :
    b6r1x_00_evBoxOk 4 ⟨1000, 1001, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_214 :
    b6r1x_00_evBoxOk 4 ⟨1001, 1002, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_215 :
    b6r1x_00_evBoxOk 4 ⟨1002, 1003, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_216 :
    b6r1x_00_evBoxOk 4 ⟨1003, 1004, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_217 :
    b6r1x_00_evBoxOk 4 ⟨1004, 1005, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_218 :
    b6r1x_00_evBoxOk 4 ⟨1005, 1006, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_219 :
    b6r1x_00_evBoxOk 4 ⟨1006, 1007, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_220 :
    b6r1x_00_evBoxOk 4 ⟨1007, 1008, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_221 :
    b6r1x_00_evBoxOk 4 ⟨1008, 1009, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_222 :
    b6r1x_00_evBoxOk 4 ⟨1009, 1010, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_223 :
    b6r1x_00_evBoxOk 4 ⟨1010, 1011, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_224 :
    b6r1x_00_evBoxOk 4 ⟨1011, 1012, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_225 :
    b6r1x_00_evBoxOk 4 ⟨1012, 1013, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_226 :
    b6r1x_00_evBoxOk 4 ⟨1013, 1014, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_227 :
    b6r1x_00_evBoxOk 4 ⟨1014, 1015, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_228 :
    b6r1x_00_evBoxOk 4 ⟨1015, 1016, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_229 :
    b6r1x_00_evBoxOk 4 ⟨1016, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_230 :
    b6r1x_00_evBoxOk 4 ⟨1017, 1018, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_231 :
    b6r1x_00_evBoxOk 4 ⟨1018, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_232 :
    b6r1x_00_evBoxOk 4 ⟨1019, 1020, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_233 :
    b6r1x_00_evBoxOk 4 ⟨1020, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_234 :
    b6r1x_00_evBoxOk 4 ⟨1021, 1022, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_235 :
    b6r1x_00_evBoxOk 4 ⟨1022, 1023, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_236 :
    b6r1x_00_evBoxOk 4 ⟨1023, 1024, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_237 :
    b6r1x_00_evBoxOk 4 ⟨1024, 1025, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_238 :
    b6r1x_00_evBoxOk 4 ⟨1025, 1026, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_239 :
    b6r1x_00_evBoxOk 4 ⟨1026, 1027, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_240 :
    b6r1x_00_evBoxOk 4 ⟨1027, 1028, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_241 :
    b6r1x_00_evBoxOk 4 ⟨1028, 1029, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_242 :
    b6r1x_00_evBoxOk 4 ⟨1029, 1031, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_243 :
    b6r1x_00_evBoxOk 4 ⟨1031, 1033, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_244 :
    b6r1x_00_evBoxOk 4 ⟨1033, 1035, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_245 :
    b6r1x_00_evBoxOk 4 ⟨1035, 1037, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_246 :
    b6r1x_00_evBoxOk 4 ⟨1037, 1039, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_247 :
    b6r1x_00_evBoxOk 4 ⟨1039, 1041, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_248 :
    b6r1x_00_evBoxOk 4 ⟨1041, 1043, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_249 :
    b6r1x_00_evBoxOk 4 ⟨1043, 1045, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_250 :
    b6r1x_00_evBoxOk 4 ⟨1045, 1047, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_251 :
    b6r1x_00_evBoxOk 4 ⟨1047, 1049, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_252 :
    b6r1x_00_evBoxOk 4 ⟨1049, 1051, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_253 :
    b6r1x_00_evBoxOk 4 ⟨1051, 1053, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_254 :
    b6r1x_00_evBoxOk 4 ⟨1053, 1055, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_255 :
    b6r1x_00_evBoxOk 4 ⟨1055, 1057, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_256 :
    b6r1x_00_evBoxOk 4 ⟨1057, 1059, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_257 :
    b6r1x_00_evBoxOk 4 ⟨1059, 1061, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_258 :
    b6r1x_00_evBoxOk 4 ⟨1061, 1063, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_259 :
    b6r1x_00_evBoxOk 4 ⟨1063, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_260 :
    b6r1x_00_evBoxOk 4 ⟨1065, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_261 :
    b6r1x_00_evBoxOk 4 ⟨1067, 1069, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_262 :
    b6r1x_00_evBoxOk 4 ⟨1069, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_263 :
    b6r1x_00_evBoxOk 4 ⟨1071, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_264 :
    b6r1x_00_evBoxOk 4 ⟨1073, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_265 :
    b6r1x_00_evBoxOk 4 ⟨1075, 1077, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_266 :
    b6r1x_00_evBoxOk 4 ⟨1077, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_267 :
    b6r1x_00_evBoxOk 4 ⟨1079, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_268 :
    b6r1x_00_evBoxOk 4 ⟨1081, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_269 :
    b6r1x_00_evBoxOk 4 ⟨1083, 1087, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_270 :
    b6r1x_00_evBoxOk 4 ⟨1087, 1091, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_271 :
    b6r1x_00_evBoxOk 4 ⟨1091, 1095, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_272 :
    b6r1x_00_evBoxOk 4 ⟨1095, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_273 :
    b6r1x_00_evBoxOk 4 ⟨1099, 1103, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_274 :
    b6r1x_00_evBoxOk 4 ⟨1103, 1107, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_275 :
    b6r1x_00_evBoxOk 4 ⟨1107, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_276 :
    b6r1x_00_evBoxOk 4 ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_277 :
    b6r1x_00_evBoxOk 4 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_278 :
    b6r1x_00_evBoxOk 4 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_279 :
    b6r1x_00_evBoxOk 4 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_280 :
    b6r1x_00_evBoxOk 4 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_281 :
    b6r1x_00_evBoxOk 4 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_282 :
    b6r1x_00_evBoxOk 4 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_283 :
    b6r1x_00_evBoxOk 4 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_284 :
    b6r1x_00_evBoxOk 4 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_285 :
    b6r1x_00_evBoxOk 4 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_286 :
    b6r1x_00_evBoxOk 4 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_287 :
    b6r1x_00_evBoxOk 4 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_288 :
    b6r1x_00_evBoxOk 4 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_289 :
    b6r1x_00_evBoxOk 4 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_290 :
    b6r1x_00_evBoxOk 4 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_291 :
    b6r1x_00_evBoxOk 4 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_292 :
    b6r1x_00_evBoxOk 4 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_293 :
    b6r1x_00_evBoxOk 4 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_294 :
    b6r1x_00_evBoxOk 4 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_295 :
    b6r1x_00_evBoxOk 4 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_296 :
    b6r1x_00_evBoxOk 4 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_297 :
    b6r1x_00_evBoxOk 4 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_298 :
    b6r1x_00_evBoxOk 4 ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_299 :
    b6r1x_00_evBoxOk 4 ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_300 :
    b6r1x_00_evBoxOk 4 ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_301 :
    b6r1x_00_evBoxOk 4 ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_302 :
    b6r1x_00_evBoxOk 4 ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_303 :
    b6r1x_00_evBoxOk 4 ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_304 :
    b6r1x_00_evBoxOk 4 ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_305 :
    b6r1x_00_evBoxOk 4 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_306 :
    b6r1x_00_evBoxOk 4 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_307 :
    b6r1x_00_evBoxOk 4 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_308 :
    b6r1x_00_evBoxOk 4 ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_309 :
    b6r1x_00_evBoxOk 4 ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_310 :
    b6r1x_00_evBoxOk 4 ⟨1247, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_311 :
    b6r1x_00_evBoxOk 4 ⟨1251, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_312 :
    b6r1x_00_evBoxOk 4 ⟨1255, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_313 :
    b6r1x_00_evBoxOk 4 ⟨1259, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_314 :
    b6r1x_00_evBoxOk 4 ⟨1263, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_315 :
    b6r1x_00_evBoxOk 4 ⟨1267, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_316 :
    b6r1x_00_evBoxOk 4 ⟨1271, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_317 :
    b6r1x_00_evBoxOk 4 ⟨1275, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_318 :
    b6r1x_00_evBoxOk 4 ⟨1279, 1283, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_319 :
    b6r1x_00_evBoxOk 4 ⟨1283, 1287, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_320 :
    b6r1x_00_evBoxOk 4 ⟨1287, 1291, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_321 :
    b6r1x_00_evBoxOk 4 ⟨1291, 1295, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_322 :
    b6r1x_00_evBoxOk 4 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_323 :
    b6r1x_00_evBoxOk 4 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_324 :
    b6r1x_00_evBoxOk 4 ⟨1299, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_325 :
    b6r1x_00_evBoxOk 4 ⟨1301, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_326 :
    b6r1x_00_evBoxOk 4 ⟨1303, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_327 :
    b6r1x_00_evBoxOk 4 ⟨1305, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_328 :
    b6r1x_00_evBoxOk 4 ⟨1307, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_329 :
    b6r1x_00_evBoxOk 4 ⟨1309, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_330 :
    b6r1x_00_evBoxOk 4 ⟨1311, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_331 :
    b6r1x_00_evBoxOk 4 ⟨1313, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_332 :
    b6r1x_00_evBoxOk 4 ⟨1315, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_333 :
    b6r1x_00_evBoxOk 4 ⟨1317, 1319, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_334 :
    b6r1x_00_evBoxOk 4 ⟨1319, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_335 :
    b6r1x_00_evBoxOk 4 ⟨1321, 1323, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_336 :
    b6r1x_00_evBoxOk 4 ⟨1323, 1325, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_337 :
    b6r1x_00_evBoxOk 4 ⟨1325, 1327, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_338 :
    b6r1x_00_evBoxOk 4 ⟨1327, 1329, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_339 :
    b6r1x_00_evBoxOk 4 ⟨1329, 1331, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_340 :
    b6r1x_00_evBoxOk 4 ⟨1331, 1333, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_341 :
    b6r1x_00_evBoxOk 4 ⟨1333, 1335, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_342 :
    b6r1x_00_evBoxOk 4 ⟨1335, 1337, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_343 :
    b6r1x_00_evBoxOk 4 ⟨1337, 1338, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_344 :
    b6r1x_00_evBoxOk 4 ⟨1338, 1339, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_345 :
    b6r1x_00_evBoxOk 4 ⟨1339, 1340, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_346 :
    b6r1x_00_evBoxOk 4 ⟨1340, 1341, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_347 :
    b6r1x_00_evBoxOk 4 ⟨1341, 1342, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_348 :
    b6r1x_00_evBoxOk 4 ⟨1342, 1343, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_349 :
    b6r1x_00_evBoxOk 4 ⟨1343, 1344, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_350 :
    b6r1x_00_evBoxOk 4 ⟨1344, 1345, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_351 :
    b6r1x_00_evBoxOk 4 ⟨1345, 1346, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_352 :
    b6r1x_00_evBoxOk 4 ⟨1346, 1347, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_353 :
    b6r1x_00_evBoxOk 4 ⟨1347, 1348, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_354 :
    b6r1x_00_evBoxOk 4 ⟨674, 675, 64, 19, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_355 :
    b6r1x_00_evBoxOk 4 ⟨675, 676, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_356 :
    b6r1x_00_evBoxOk 4 ⟨676, 677, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_357 :
    b6r1x_00_evBoxOk 4 ⟨677, 678, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_358 :
    b6r1x_00_evBoxOk 4 ⟨678, 679, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_359 :
    b6r1x_00_evBoxOk 4 ⟨679, 680, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_360 :
    b6r1x_00_evBoxOk 4 ⟨680, 681, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_361 :
    b6r1x_00_evBoxOk 4 ⟨681, 682, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_362 :
    b6r1x_00_evBoxOk 4 ⟨682, 683, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_363 :
    b6r1x_00_evBoxOk 4 ⟨683, 684, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_364 :
    b6r1x_00_evBoxOk 4 ⟨684, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_365 :
    b6r1x_00_evBoxOk 4 ⟨685, 686, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_366 :
    b6r1x_00_evBoxOk 4 ⟨686, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_367 :
    b6r1x_00_evBoxOk 4 ⟨687, 688, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_368 :
    b6r1x_00_evBoxOk 4 ⟨688, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_369 :
    b6r1x_00_evBoxOk 4 ⟨689, 690, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_370 :
    b6r1x_00_evBoxOk 4 ⟨345, 346, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_371 :
    b6r1x_00_evBoxOk 4 ⟨346, 347, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_372 :
    b6r1x_00_evBoxOk 4 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_373 :
    b6r1x_00_evBoxOk 4 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_374 :
    b6r1x_00_evBoxOk 4 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_375 :
    b6r1x_00_evBoxOk 4 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_376 :
    b6r1x_00_evBoxOk 4 ⟨351, 352, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_377 :
    b6r1x_00_evBoxOk 4 ⟨352, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_378 :
    b6r1x_00_evBoxOk 4 ⟨353, 354, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_379 :
    b6r1x_00_evBoxOk 4 ⟨354, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_380 :
    b6r1x_00_evBoxOk 4 ⟨355, 356, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_381 :
    b6r1x_00_evBoxOk 4 ⟨356, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_382 :
    b6r1x_00_evBoxOk 4 ⟨357, 358, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_383 :
    b6r1x_00_evBoxOk 4 ⟨358, 359, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_384 :
    b6r1x_00_evBoxOk 4 ⟨359, 361, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_385 :
    b6r1x_00_evBoxOk 4 ⟨361, 363, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_386 :
    b6r1x_00_evBoxOk 4 ⟨363, 365, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_387 :
    b6r1x_00_evBoxOk 4 ⟨365, 367, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_388 :
    b6r1x_00_evBoxOk 4 ⟨367, 369, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_389 :
    b6r1x_00_evBoxOk 4 ⟨369, 371, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_390 :
    b6r1x_00_evBoxOk 4 ⟨371, 373, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_391 :
    b6r1x_00_evBoxOk 4 ⟨373, 375, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_392 :
    b6r1x_00_evBoxOk 4 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_393 :
    b6r1x_00_evBoxOk 4 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_394 :
    b6r1x_00_evBoxOk 4 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_395 :
    b6r1x_00_evBoxOk 4 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_396 :
    b6r1x_00_evBoxOk 4 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_397 :
    b6r1x_00_evBoxOk 4 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_398 :
    b6r1x_00_evBoxOk 4 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_399 :
    b6r1x_00_evBoxOk 4 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_400 :
    b6r1x_00_evBoxOk 4 ⟨391, 395, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_401 :
    b6r1x_00_evBoxOk 4 ⟨395, 399, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_402 :
    b6r1x_00_evBoxOk 4 ⟨399, 403, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_403 :
    b6r1x_00_evBoxOk 4 ⟨403, 407, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_404 :
    b6r1x_00_evBoxOk 4 ⟨407, 411, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_405 :
    b6r1x_00_evBoxOk 4 ⟨411, 415, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_406 :
    b6r1x_00_evBoxOk 4 ⟨415, 419, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_407 :
    b6r1x_00_evBoxOk 4 ⟨419, 423, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_408 :
    b6r1x_00_evBoxOk 4 ⟨423, 427, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_409 :
    b6r1x_00_evBoxOk 4 ⟨427, 431, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_410 :
    b6r1x_00_evBoxOk 4 ⟨431, 435, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_411 :
    b6r1x_00_evBoxOk 4 ⟨435, 439, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_412 :
    b6r1x_00_evBoxOk 4 ⟨439, 443, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_413 :
    b6r1x_00_evBoxOk 4 ⟨443, 447, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_414 :
    b6r1x_00_evBoxOk 4 ⟨447, 451, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_415 :
    b6r1x_00_evBoxOk 4 ⟨451, 459, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_416 :
    b6r1x_00_evBoxOk 4 ⟨459, 467, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_417 :
    b6r1x_00_evBoxOk 4 ⟨467, 475, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_418 :
    b6r1x_00_evBoxOk 4 ⟨475, 483, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_419 :
    b6r1x_00_evBoxOk 4 ⟨483, 491, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_420 :
    b6r1x_00_evBoxOk 4 ⟨491, 499, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_421 :
    b6r1x_00_evBoxOk 4 ⟨499, 507, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_422 :
    b6r1x_00_evBoxOk 4 ⟨507, 515, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_423 :
    b6r1x_00_evBoxOk 4 ⟨515, 523, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_424 :
    b6r1x_00_evBoxOk 4 ⟨523, 531, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_425 :
    b6r1x_00_evBoxOk 4 ⟨531, 539, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_426 :
    b6r1x_00_evBoxOk 4 ⟨539, 547, 32, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_427 :
    b6r1x_00_evBoxOk 4 ⟨547, 555, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_428 :
    b6r1x_00_evBoxOk 4 ⟨555, 563, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_429 :
    b6r1x_00_evBoxOk 4 ⟨563, 571, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_430 :
    b6r1x_00_evBoxOk 4 ⟨571, 587, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_431 :
    b6r1x_00_evBoxOk 4 ⟨587, 603, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_432 :
    b6r1x_00_evBoxOk 4 ⟨603, 619, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_433 :
    b6r1x_00_evBoxOk 4 ⟨619, 635, 32, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_434 :
    b6r1x_00_evBoxOk 4 ⟨635, 651, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_435 :
    b6r1x_00_evBoxOk 4 ⟨651, 667, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_436 :
    b6r1x_00_evBoxOk 4 ⟨667, 683, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_437 :
    b6r1x_00_evBoxOk 4 ⟨683, 699, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_438 :
    b6r1x_00_evBoxOk 4 ⟨699, 715, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_439 :
    b6r1x_00_evBoxOk 4 ⟨715, 731, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_440 :
    b6r1x_00_evBoxOk 4 ⟨731, 747, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_441 :
    b6r1x_00_evBoxOk 4 ⟨747, 763, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_442 :
    b6r1x_00_evBoxOk 4 ⟨763, 779, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_443 :
    b6r1x_00_evBoxOk 4 ⟨779, 795, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_444 :
    b6r1x_00_evBoxOk 4 ⟨795, 811, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_445 :
    b6r1x_00_evBoxOk 4 ⟨811, 827, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_446 :
    b6r1x_00_evBoxOk 4 ⟨827, 859, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_447 :
    b6r1x_00_evBoxOk 4 ⟨859, 891, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_448 :
    b6r1x_00_evBoxOk 4 ⟨891, 923, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_449 :
    b6r1x_00_evBoxOk 4 ⟨923, 955, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_450 :
    b6r1x_00_evBoxOk 4 ⟨955, 987, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_451 :
    b6r1x_00_evBoxOk 4 ⟨987, 1019, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_452 :
    b6r1x_00_evBoxOk 4 ⟨1019, 1051, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_453 :
    b6r1x_00_evBoxOk 4 ⟨1051, 1083, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_454 :
    b6r1x_00_evBoxOk 4 ⟨1083, 1115, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_455 :
    b6r1x_00_evBoxOk 4 ⟨1115, 1147, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_456 :
    b6r1x_00_evBoxOk 4 ⟨1147, 1179, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_457 :
    b6r1x_00_evBoxOk 4 ⟨1179, 1211, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_458 :
    b6r1x_00_evBoxOk 4 ⟨1211, 1243, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_459 :
    b6r1x_00_evBoxOk 4 ⟨1243, 1275, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_460 :
    b6r1x_00_evBoxOk 4 ⟨1275, 1307, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_461 :
    b6r1x_00_evBoxOk 4 ⟨1307, 1339, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_462 :
    b6r1x_00_evBoxOk 4 ⟨1339, 1371, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_463 :
    b6r1x_00_evBoxOk 4 ⟨1371, 1435, 32, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_464 :
    b6r1x_00_evBoxOk 4 ⟨2870, 2971, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_465 :
    b6r1x_00_evBoxOk 4 ⟨2971, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1x_00_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      706 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      5 1 (b6r1x_00_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_59 <|
  hr
private theorem b6r1x_00_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      417 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      706 128 (b6r1x_00_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_119 <|
  hr
private theorem b6r1x_00_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      967 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      417 64 (b6r1x_00_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_179 <|
  hr
private theorem b6r1x_00_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      1027 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      967 128 (b6r1x_00_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_239 <|
  hr
private theorem b6r1x_00_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      1207 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      1027 128 (b6r1x_00_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_299 <|
  hr
private theorem b6r1x_00_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      680 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      1207 128 (b6r1x_00_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_359 <|
  hr
private theorem b6r1x_00_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      491 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      680 64 (b6r1x_00_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_419 <|
  hr
private theorem b6r1x_00_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      491 32 b6r1x_00_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1x_00_ev4_465 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r1x_00_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1x_00_m11 b6r1x_00_m12 b6r1x_00_m22
      b6r1x_00_m11Col b6r1x_00_m12Col b6r1x_00_m22Col
      b6r1x_00_hsI b6r1x_00_hσI b6r1x_00_heI
      4 48 1
      5 1 b6r1x_00_ev4_boxes = true :=
  b6r1x_00_ev4_ok_s0 <|
  b6r1x_00_ev4_ok_s1 <|
  b6r1x_00_ev4_ok_s2 <|
  b6r1x_00_ev4_ok_s3 <|
  b6r1x_00_ev4_ok_s4 <|
  b6r1x_00_ev4_ok_s5 <|
  b6r1x_00_ev4_ok_s6 <|
  b6r1x_00_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
