/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A05bCore

/-!
# Mixed Even Chunk 2 for `[0.517525,0.5177]x[1.39825,1.3985]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6r3a_05b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_05b_ev4_0 :
    b6r3a_05b_evBoxOk 4 ⟨1280, 1281, 256, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_1 :
    b6r3a_05b_evBoxOk 4 ⟨1281, 1282, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_2 :
    b6r3a_05b_evBoxOk 4 ⟨1282, 1283, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_3 :
    b6r3a_05b_evBoxOk 4 ⟨1283, 1284, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_4 :
    b6r3a_05b_evBoxOk 4 ⟨1284, 1285, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_5 :
    b6r3a_05b_evBoxOk 4 ⟨1285, 1286, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_6 :
    b6r3a_05b_evBoxOk 4 ⟨2572, 2573, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_7 :
    b6r3a_05b_evBoxOk 4 ⟨2573, 2574, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_8 :
    b6r3a_05b_evBoxOk 4 ⟨2574, 2575, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_9 :
    b6r3a_05b_evBoxOk 4 ⟨2575, 2576, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_10 :
    b6r3a_05b_evBoxOk 4 ⟨2576, 2577, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_11 :
    b6r3a_05b_evBoxOk 4 ⟨2577, 2578, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_12 :
    b6r3a_05b_evBoxOk 4 ⟨2578, 2579, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_13 :
    b6r3a_05b_evBoxOk 4 ⟨2579, 2580, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_14 :
    b6r3a_05b_evBoxOk 4 ⟨2580, 2581, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_15 :
    b6r3a_05b_evBoxOk 4 ⟨2581, 2582, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_16 :
    b6r3a_05b_evBoxOk 4 ⟨2582, 2583, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_17 :
    b6r3a_05b_evBoxOk 4 ⟨2583, 2584, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_18 :
    b6r3a_05b_evBoxOk 4 ⟨1292, 1293, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_19 :
    b6r3a_05b_evBoxOk 4 ⟨1293, 1294, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_20 :
    b6r3a_05b_evBoxOk 4 ⟨1294, 1295, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_21 :
    b6r3a_05b_evBoxOk 4 ⟨1295, 1296, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_22 :
    b6r3a_05b_evBoxOk 4 ⟨1296, 1297, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_23 :
    b6r3a_05b_evBoxOk 4 ⟨1297, 1298, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_24 :
    b6r3a_05b_evBoxOk 4 ⟨649, 650, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_25 :
    b6r3a_05b_evBoxOk 4 ⟨650, 651, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_26 :
    b6r3a_05b_evBoxOk 4 ⟨651, 652, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_27 :
    b6r3a_05b_evBoxOk 4 ⟨652, 653, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_28 :
    b6r3a_05b_evBoxOk 4 ⟨653, 654, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_29 :
    b6r3a_05b_evBoxOk 4 ⟨654, 655, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_30 :
    b6r3a_05b_evBoxOk 4 ⟨655, 656, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_31 :
    b6r3a_05b_evBoxOk 4 ⟨656, 657, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_32 :
    b6r3a_05b_evBoxOk 4 ⟨657, 659, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_33 :
    b6r3a_05b_evBoxOk 4 ⟨659, 661, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_34 :
    b6r3a_05b_evBoxOk 4 ⟨661, 663, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_35 :
    b6r3a_05b_evBoxOk 4 ⟨663, 665, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_36 :
    b6r3a_05b_evBoxOk 4 ⟨665, 667, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_37 :
    b6r3a_05b_evBoxOk 4 ⟨667, 669, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_38 :
    b6r3a_05b_evBoxOk 4 ⟨669, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_39 :
    b6r3a_05b_evBoxOk 4 ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_40 :
    b6r3a_05b_evBoxOk 4 ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_41 :
    b6r3a_05b_evBoxOk 4 ⟨675, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_42 :
    b6r3a_05b_evBoxOk 4 ⟨677, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_43 :
    b6r3a_05b_evBoxOk 4 ⟨679, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_44 :
    b6r3a_05b_evBoxOk 4 ⟨681, 683, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_45 :
    b6r3a_05b_evBoxOk 4 ⟨683, 684, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_46 :
    b6r3a_05b_evBoxOk 4 ⟨684, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_47 :
    b6r3a_05b_evBoxOk 4 ⟨685, 686, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_48 :
    b6r3a_05b_evBoxOk 4 ⟨686, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_49 :
    b6r3a_05b_evBoxOk 4 ⟨687, 688, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_50 :
    b6r3a_05b_evBoxOk 4 ⟨688, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_51 :
    b6r3a_05b_evBoxOk 4 ⟨689, 690, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_52 :
    b6r3a_05b_evBoxOk 4 ⟨690, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_53 :
    b6r3a_05b_evBoxOk 4 ⟨691, 692, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_54 :
    b6r3a_05b_evBoxOk 4 ⟨692, 693, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_55 :
    b6r3a_05b_evBoxOk 4 ⟨693, 694, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_56 :
    b6r3a_05b_evBoxOk 4 ⟨694, 695, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_57 :
    b6r3a_05b_evBoxOk 4 ⟨1390, 1391, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_58 :
    b6r3a_05b_evBoxOk 4 ⟨1391, 1392, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_59 :
    b6r3a_05b_evBoxOk 4 ⟨1392, 1393, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_60 :
    b6r3a_05b_evBoxOk 4 ⟨1393, 1394, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_61 :
    b6r3a_05b_evBoxOk 4 ⟨1394, 1395, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_62 :
    b6r3a_05b_evBoxOk 4 ⟨1395, 1396, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_63 :
    b6r3a_05b_evBoxOk 4 ⟨1396, 1397, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_64 :
    b6r3a_05b_evBoxOk 4 ⟨1397, 1398, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_65 :
    b6r3a_05b_evBoxOk 4 ⟨1398, 1399, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_66 :
    b6r3a_05b_evBoxOk 4 ⟨1399, 1400, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_67 :
    b6r3a_05b_evBoxOk 4 ⟨1400, 1401, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_68 :
    b6r3a_05b_evBoxOk 4 ⟨1401, 1402, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_69 :
    b6r3a_05b_evBoxOk 4 ⟨1402, 1403, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_70 :
    b6r3a_05b_evBoxOk 4 ⟨1403, 1404, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_71 :
    b6r3a_05b_evBoxOk 4 ⟨1404, 1405, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_72 :
    b6r3a_05b_evBoxOk 4 ⟨1405, 1406, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_73 :
    b6r3a_05b_evBoxOk 4 ⟨1406, 1407, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_74 :
    b6r3a_05b_evBoxOk 4 ⟨1407, 1408, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_75 :
    b6r3a_05b_evBoxOk 4 ⟨1408, 1409, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_76 :
    b6r3a_05b_evBoxOk 4 ⟨1409, 1410, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_77 :
    b6r3a_05b_evBoxOk 4 ⟨1410, 1411, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_78 :
    b6r3a_05b_evBoxOk 4 ⟨1411, 1412, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_79 :
    b6r3a_05b_evBoxOk 4 ⟨706, 707, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_80 :
    b6r3a_05b_evBoxOk 4 ⟨707, 708, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_81 :
    b6r3a_05b_evBoxOk 4 ⟨708, 709, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_82 :
    b6r3a_05b_evBoxOk 4 ⟨709, 710, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_83 :
    b6r3a_05b_evBoxOk 4 ⟨710, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_84 :
    b6r3a_05b_evBoxOk 4 ⟨711, 712, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_85 :
    b6r3a_05b_evBoxOk 4 ⟨712, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_86 :
    b6r3a_05b_evBoxOk 4 ⟨713, 714, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_87 :
    b6r3a_05b_evBoxOk 4 ⟨714, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_88 :
    b6r3a_05b_evBoxOk 4 ⟨715, 716, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_89 :
    b6r3a_05b_evBoxOk 4 ⟨716, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_90 :
    b6r3a_05b_evBoxOk 4 ⟨717, 718, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_91 :
    b6r3a_05b_evBoxOk 4 ⟨718, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_92 :
    b6r3a_05b_evBoxOk 4 ⟨719, 720, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_93 :
    b6r3a_05b_evBoxOk 4 ⟨360, 361, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_94 :
    b6r3a_05b_evBoxOk 4 ⟨361, 362, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_95 :
    b6r3a_05b_evBoxOk 4 ⟨362, 363, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_96 :
    b6r3a_05b_evBoxOk 4 ⟨363, 364, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_97 :
    b6r3a_05b_evBoxOk 4 ⟨364, 365, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_98 :
    b6r3a_05b_evBoxOk 4 ⟨365, 366, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_99 :
    b6r3a_05b_evBoxOk 4 ⟨366, 367, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_100 :
    b6r3a_05b_evBoxOk 4 ⟨367, 368, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_101 :
    b6r3a_05b_evBoxOk 4 ⟨368, 369, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_102 :
    b6r3a_05b_evBoxOk 4 ⟨369, 370, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_103 :
    b6r3a_05b_evBoxOk 4 ⟨370, 371, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_104 :
    b6r3a_05b_evBoxOk 4 ⟨371, 372, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_105 :
    b6r3a_05b_evBoxOk 4 ⟨372, 373, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_106 :
    b6r3a_05b_evBoxOk 4 ⟨373, 374, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_107 :
    b6r3a_05b_evBoxOk 4 ⟨374, 375, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_108 :
    b6r3a_05b_evBoxOk 4 ⟨375, 376, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_109 :
    b6r3a_05b_evBoxOk 4 ⟨376, 377, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_110 :
    b6r3a_05b_evBoxOk 4 ⟨377, 378, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_111 :
    b6r3a_05b_evBoxOk 4 ⟨378, 379, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_112 :
    b6r3a_05b_evBoxOk 4 ⟨379, 380, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_113 :
    b6r3a_05b_evBoxOk 4 ⟨380, 381, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_114 :
    b6r3a_05b_evBoxOk 4 ⟨381, 382, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_115 :
    b6r3a_05b_evBoxOk 4 ⟨382, 383, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_116 :
    b6r3a_05b_evBoxOk 4 ⟨383, 385, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_117 :
    b6r3a_05b_evBoxOk 4 ⟨385, 387, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_118 :
    b6r3a_05b_evBoxOk 4 ⟨387, 389, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_119 :
    b6r3a_05b_evBoxOk 4 ⟨389, 391, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_120 :
    b6r3a_05b_evBoxOk 4 ⟨391, 393, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_121 :
    b6r3a_05b_evBoxOk 4 ⟨393, 395, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_122 :
    b6r3a_05b_evBoxOk 4 ⟨395, 397, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_123 :
    b6r3a_05b_evBoxOk 4 ⟨397, 399, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_124 :
    b6r3a_05b_evBoxOk 4 ⟨399, 401, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_125 :
    b6r3a_05b_evBoxOk 4 ⟨401, 403, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_126 :
    b6r3a_05b_evBoxOk 4 ⟨403, 405, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_127 :
    b6r3a_05b_evBoxOk 4 ⟨405, 407, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_128 :
    b6r3a_05b_evBoxOk 4 ⟨407, 409, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_129 :
    b6r3a_05b_evBoxOk 4 ⟨409, 411, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_130 :
    b6r3a_05b_evBoxOk 4 ⟨411, 413, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_131 :
    b6r3a_05b_evBoxOk 4 ⟨413, 415, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_132 :
    b6r3a_05b_evBoxOk 4 ⟨415, 417, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_133 :
    b6r3a_05b_evBoxOk 4 ⟨417, 419, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_134 :
    b6r3a_05b_evBoxOk 4 ⟨419, 421, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_135 :
    b6r3a_05b_evBoxOk 4 ⟨421, 423, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_136 :
    b6r3a_05b_evBoxOk 4 ⟨423, 425, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_137 :
    b6r3a_05b_evBoxOk 4 ⟨425, 427, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_138 :
    b6r3a_05b_evBoxOk 4 ⟨427, 429, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_139 :
    b6r3a_05b_evBoxOk 4 ⟨429, 431, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_140 :
    b6r3a_05b_evBoxOk 4 ⟨431, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_141 :
    b6r3a_05b_evBoxOk 4 ⟨433, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_142 :
    b6r3a_05b_evBoxOk 4 ⟨435, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_143 :
    b6r3a_05b_evBoxOk 4 ⟨437, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_144 :
    b6r3a_05b_evBoxOk 4 ⟨439, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_145 :
    b6r3a_05b_evBoxOk 4 ⟨441, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_146 :
    b6r3a_05b_evBoxOk 4 ⟨443, 444, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_147 :
    b6r3a_05b_evBoxOk 4 ⟨444, 445, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_148 :
    b6r3a_05b_evBoxOk 4 ⟨445, 446, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_149 :
    b6r3a_05b_evBoxOk 4 ⟨446, 447, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_150 :
    b6r3a_05b_evBoxOk 4 ⟨447, 448, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_151 :
    b6r3a_05b_evBoxOk 4 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_152 :
    b6r3a_05b_evBoxOk 4 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_153 :
    b6r3a_05b_evBoxOk 4 ⟨450, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_154 :
    b6r3a_05b_evBoxOk 4 ⟨451, 452, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_155 :
    b6r3a_05b_evBoxOk 4 ⟨452, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_156 :
    b6r3a_05b_evBoxOk 4 ⟨453, 454, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_157 :
    b6r3a_05b_evBoxOk 4 ⟨454, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_158 :
    b6r3a_05b_evBoxOk 4 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_159 :
    b6r3a_05b_evBoxOk 4 ⟨456, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_160 :
    b6r3a_05b_evBoxOk 4 ⟨457, 458, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_161 :
    b6r3a_05b_evBoxOk 4 ⟨458, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_162 :
    b6r3a_05b_evBoxOk 4 ⟨459, 460, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_163 :
    b6r3a_05b_evBoxOk 4 ⟨460, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_164 :
    b6r3a_05b_evBoxOk 4 ⟨461, 462, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_165 :
    b6r3a_05b_evBoxOk 4 ⟨924, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_166 :
    b6r3a_05b_evBoxOk 4 ⟨925, 926, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_167 :
    b6r3a_05b_evBoxOk 4 ⟨926, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_168 :
    b6r3a_05b_evBoxOk 4 ⟨927, 928, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_169 :
    b6r3a_05b_evBoxOk 4 ⟨928, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_170 :
    b6r3a_05b_evBoxOk 4 ⟨929, 930, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_171 :
    b6r3a_05b_evBoxOk 4 ⟨930, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_172 :
    b6r3a_05b_evBoxOk 4 ⟨931, 932, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_173 :
    b6r3a_05b_evBoxOk 4 ⟨932, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_174 :
    b6r3a_05b_evBoxOk 4 ⟨933, 934, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_175 :
    b6r3a_05b_evBoxOk 4 ⟨934, 935, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_176 :
    b6r3a_05b_evBoxOk 4 ⟨935, 936, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_177 :
    b6r3a_05b_evBoxOk 4 ⟨936, 937, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_178 :
    b6r3a_05b_evBoxOk 4 ⟨1874, 1875, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_179 :
    b6r3a_05b_evBoxOk 4 ⟨1875, 1876, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_180 :
    b6r3a_05b_evBoxOk 4 ⟨1876, 1877, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_181 :
    b6r3a_05b_evBoxOk 4 ⟨1877, 1878, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_182 :
    b6r3a_05b_evBoxOk 4 ⟨1878, 1879, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_183 :
    b6r3a_05b_evBoxOk 4 ⟨1879, 1880, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_184 :
    b6r3a_05b_evBoxOk 4 ⟨1880, 1881, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_185 :
    b6r3a_05b_evBoxOk 4 ⟨1881, 1882, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_186 :
    b6r3a_05b_evBoxOk 4 ⟨1882, 1883, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_187 :
    b6r3a_05b_evBoxOk 4 ⟨1883, 1884, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_188 :
    b6r3a_05b_evBoxOk 4 ⟨1884, 1885, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_189 :
    b6r3a_05b_evBoxOk 4 ⟨1885, 1886, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_190 :
    b6r3a_05b_evBoxOk 4 ⟨1886, 1887, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_191 :
    b6r3a_05b_evBoxOk 4 ⟨1887, 1888, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_192 :
    b6r3a_05b_evBoxOk 4 ⟨1888, 1889, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_193 :
    b6r3a_05b_evBoxOk 4 ⟨1889, 1890, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_194 :
    b6r3a_05b_evBoxOk 4 ⟨1890, 1891, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_195 :
    b6r3a_05b_evBoxOk 4 ⟨1891, 1892, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_196 :
    b6r3a_05b_evBoxOk 4 ⟨1892, 1893, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_197 :
    b6r3a_05b_evBoxOk 4 ⟨1893, 1894, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_198 :
    b6r3a_05b_evBoxOk 4 ⟨1894, 1895, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_199 :
    b6r3a_05b_evBoxOk 4 ⟨1895, 1896, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_200 :
    b6r3a_05b_evBoxOk 4 ⟨1896, 1897, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_201 :
    b6r3a_05b_evBoxOk 4 ⟨1897, 1898, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_202 :
    b6r3a_05b_evBoxOk 4 ⟨1898, 1899, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_203 :
    b6r3a_05b_evBoxOk 4 ⟨1899, 1900, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_204 :
    b6r3a_05b_evBoxOk 4 ⟨1900, 1901, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_205 :
    b6r3a_05b_evBoxOk 4 ⟨1901, 1902, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_206 :
    b6r3a_05b_evBoxOk 4 ⟨1902, 1903, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_207 :
    b6r3a_05b_evBoxOk 4 ⟨1903, 1904, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_208 :
    b6r3a_05b_evBoxOk 4 ⟨1904, 1905, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_209 :
    b6r3a_05b_evBoxOk 4 ⟨1905, 1907, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_210 :
    b6r3a_05b_evBoxOk 4 ⟨1907, 1909, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_211 :
    b6r3a_05b_evBoxOk 4 ⟨1909, 1911, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_212 :
    b6r3a_05b_evBoxOk 4 ⟨1911, 1913, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_213 :
    b6r3a_05b_evBoxOk 4 ⟨1913, 1915, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_214 :
    b6r3a_05b_evBoxOk 4 ⟨1915, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_215 :
    b6r3a_05b_evBoxOk 4 ⟨1917, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_216 :
    b6r3a_05b_evBoxOk 4 ⟨1919, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_217 :
    b6r3a_05b_evBoxOk 4 ⟨1921, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_218 :
    b6r3a_05b_evBoxOk 4 ⟨1923, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_219 :
    b6r3a_05b_evBoxOk 4 ⟨1925, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_220 :
    b6r3a_05b_evBoxOk 4 ⟨1927, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_221 :
    b6r3a_05b_evBoxOk 4 ⟨1929, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_222 :
    b6r3a_05b_evBoxOk 4 ⟨1931, 1933, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_223 :
    b6r3a_05b_evBoxOk 4 ⟨1933, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_224 :
    b6r3a_05b_evBoxOk 4 ⟨1935, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_225 :
    b6r3a_05b_evBoxOk 4 ⟨1937, 1939, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_226 :
    b6r3a_05b_evBoxOk 4 ⟨1939, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_227 :
    b6r3a_05b_evBoxOk 4 ⟨1941, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_228 :
    b6r3a_05b_evBoxOk 4 ⟨1943, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_229 :
    b6r3a_05b_evBoxOk 4 ⟨1945, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_230 :
    b6r3a_05b_evBoxOk 4 ⟨1947, 1949, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_231 :
    b6r3a_05b_evBoxOk 4 ⟨1949, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_232 :
    b6r3a_05b_evBoxOk 4 ⟨1951, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_233 :
    b6r3a_05b_evBoxOk 4 ⟨1953, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_234 :
    b6r3a_05b_evBoxOk 4 ⟨1955, 1957, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_235 :
    b6r3a_05b_evBoxOk 4 ⟨1957, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_236 :
    b6r3a_05b_evBoxOk 4 ⟨1959, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_237 :
    b6r3a_05b_evBoxOk 4 ⟨1961, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_238 :
    b6r3a_05b_evBoxOk 4 ⟨1963, 1965, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_239 :
    b6r3a_05b_evBoxOk 4 ⟨1965, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_240 :
    b6r3a_05b_evBoxOk 4 ⟨1967, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_241 :
    b6r3a_05b_evBoxOk 4 ⟨1969, 1971, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_242 :
    b6r3a_05b_evBoxOk 4 ⟨1971, 1973, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_243 :
    b6r3a_05b_evBoxOk 4 ⟨1973, 1975, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_244 :
    b6r3a_05b_evBoxOk 4 ⟨1975, 1977, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_245 :
    b6r3a_05b_evBoxOk 4 ⟨1977, 1979, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_246 :
    b6r3a_05b_evBoxOk 4 ⟨1979, 1981, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_247 :
    b6r3a_05b_evBoxOk 4 ⟨1981, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_248 :
    b6r3a_05b_evBoxOk 4 ⟨1983, 1985, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_249 :
    b6r3a_05b_evBoxOk 4 ⟨1985, 1987, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_250 :
    b6r3a_05b_evBoxOk 4 ⟨1987, 1989, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_251 :
    b6r3a_05b_evBoxOk 4 ⟨1989, 1991, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_252 :
    b6r3a_05b_evBoxOk 4 ⟨1991, 1993, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_253 :
    b6r3a_05b_evBoxOk 4 ⟨1993, 1995, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_254 :
    b6r3a_05b_evBoxOk 4 ⟨1995, 1997, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_255 :
    b6r3a_05b_evBoxOk 4 ⟨1997, 1999, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_256 :
    b6r3a_05b_evBoxOk 4 ⟨1999, 2001, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_257 :
    b6r3a_05b_evBoxOk 4 ⟨2001, 2003, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_258 :
    b6r3a_05b_evBoxOk 4 ⟨2003, 2005, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_259 :
    b6r3a_05b_evBoxOk 4 ⟨2005, 2007, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_260 :
    b6r3a_05b_evBoxOk 4 ⟨2007, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_261 :
    b6r3a_05b_evBoxOk 4 ⟨2009, 2011, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_262 :
    b6r3a_05b_evBoxOk 4 ⟨2011, 2013, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_263 :
    b6r3a_05b_evBoxOk 4 ⟨2013, 2015, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_264 :
    b6r3a_05b_evBoxOk 4 ⟨2015, 2017, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_265 :
    b6r3a_05b_evBoxOk 4 ⟨2017, 2019, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_266 :
    b6r3a_05b_evBoxOk 4 ⟨2019, 2021, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_267 :
    b6r3a_05b_evBoxOk 4 ⟨2021, 2023, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_268 :
    b6r3a_05b_evBoxOk 4 ⟨2023, 2025, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_269 :
    b6r3a_05b_evBoxOk 4 ⟨2025, 2027, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_270 :
    b6r3a_05b_evBoxOk 4 ⟨2027, 2029, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_271 :
    b6r3a_05b_evBoxOk 4 ⟨2029, 2031, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_272 :
    b6r3a_05b_evBoxOk 4 ⟨2031, 2033, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_273 :
    b6r3a_05b_evBoxOk 4 ⟨2033, 2035, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_274 :
    b6r3a_05b_evBoxOk 4 ⟨2035, 2037, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_275 :
    b6r3a_05b_evBoxOk 4 ⟨2037, 2039, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_276 :
    b6r3a_05b_evBoxOk 4 ⟨2039, 2041, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_277 :
    b6r3a_05b_evBoxOk 4 ⟨2041, 2043, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_278 :
    b6r3a_05b_evBoxOk 4 ⟨2043, 2045, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_279 :
    b6r3a_05b_evBoxOk 4 ⟨2045, 2047, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_280 :
    b6r3a_05b_evBoxOk 4 ⟨2047, 2049, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_281 :
    b6r3a_05b_evBoxOk 4 ⟨2049, 2050, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_282 :
    b6r3a_05b_evBoxOk 4 ⟨2050, 2051, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_283 :
    b6r3a_05b_evBoxOk 4 ⟨2051, 2052, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_284 :
    b6r3a_05b_evBoxOk 4 ⟨2052, 2053, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_285 :
    b6r3a_05b_evBoxOk 4 ⟨2053, 2054, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_286 :
    b6r3a_05b_evBoxOk 4 ⟨2054, 2055, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_287 :
    b6r3a_05b_evBoxOk 4 ⟨2055, 2056, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_288 :
    b6r3a_05b_evBoxOk 4 ⟨2056, 2057, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_289 :
    b6r3a_05b_evBoxOk 4 ⟨2057, 2058, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_290 :
    b6r3a_05b_evBoxOk 4 ⟨2058, 2059, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_291 :
    b6r3a_05b_evBoxOk 4 ⟨2059, 2060, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_292 :
    b6r3a_05b_evBoxOk 4 ⟨2060, 2061, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_293 :
    b6r3a_05b_evBoxOk 4 ⟨2061, 2062, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_294 :
    b6r3a_05b_evBoxOk 4 ⟨2062, 2063, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_295 :
    b6r3a_05b_evBoxOk 4 ⟨2063, 2064, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_296 :
    b6r3a_05b_evBoxOk 4 ⟨2064, 2065, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_297 :
    b6r3a_05b_evBoxOk 4 ⟨2065, 2066, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_298 :
    b6r3a_05b_evBoxOk 4 ⟨2066, 2067, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_299 :
    b6r3a_05b_evBoxOk 4 ⟨2067, 2068, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_300 :
    b6r3a_05b_evBoxOk 4 ⟨2068, 2069, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_301 :
    b6r3a_05b_evBoxOk 4 ⟨2069, 2070, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_302 :
    b6r3a_05b_evBoxOk 4 ⟨2070, 2071, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_303 :
    b6r3a_05b_evBoxOk 4 ⟨2071, 2072, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_304 :
    b6r3a_05b_evBoxOk 4 ⟨2072, 2073, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_305 :
    b6r3a_05b_evBoxOk 4 ⟨2073, 2074, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_306 :
    b6r3a_05b_evBoxOk 4 ⟨2074, 2075, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_307 :
    b6r3a_05b_evBoxOk 4 ⟨2075, 2076, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_308 :
    b6r3a_05b_evBoxOk 4 ⟨2076, 2077, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_309 :
    b6r3a_05b_evBoxOk 4 ⟨2077, 2078, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_310 :
    b6r3a_05b_evBoxOk 4 ⟨2078, 2079, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_311 :
    b6r3a_05b_evBoxOk 4 ⟨2079, 2080, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_312 :
    b6r3a_05b_evBoxOk 4 ⟨2080, 2081, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_313 :
    b6r3a_05b_evBoxOk 4 ⟨2081, 2082, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_314 :
    b6r3a_05b_evBoxOk 4 ⟨2082, 2083, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_315 :
    b6r3a_05b_evBoxOk 4 ⟨2083, 2084, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_316 :
    b6r3a_05b_evBoxOk 4 ⟨2084, 2085, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_317 :
    b6r3a_05b_evBoxOk 4 ⟨2085, 2086, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_318 :
    b6r3a_05b_evBoxOk 4 ⟨2086, 2087, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_319 :
    b6r3a_05b_evBoxOk 4 ⟨2087, 2088, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_320 :
    b6r3a_05b_evBoxOk 4 ⟨2088, 2089, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_321 :
    b6r3a_05b_evBoxOk 4 ⟨2089, 2091, 256, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_322 :
    b6r3a_05b_evBoxOk 4 ⟨2091, 2093, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_323 :
    b6r3a_05b_evBoxOk 4 ⟨2093, 2095, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_324 :
    b6r3a_05b_evBoxOk 4 ⟨2095, 2097, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_325 :
    b6r3a_05b_evBoxOk 4 ⟨2097, 2099, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_326 :
    b6r3a_05b_evBoxOk 4 ⟨2099, 2101, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_327 :
    b6r3a_05b_evBoxOk 4 ⟨2101, 2103, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_328 :
    b6r3a_05b_evBoxOk 4 ⟨2103, 2105, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_329 :
    b6r3a_05b_evBoxOk 4 ⟨2105, 2107, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_330 :
    b6r3a_05b_evBoxOk 4 ⟨2107, 2109, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_331 :
    b6r3a_05b_evBoxOk 4 ⟨2109, 2111, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_332 :
    b6r3a_05b_evBoxOk 4 ⟨2111, 2113, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_333 :
    b6r3a_05b_evBoxOk 4 ⟨2113, 2115, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_334 :
    b6r3a_05b_evBoxOk 4 ⟨2115, 2117, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_335 :
    b6r3a_05b_evBoxOk 4 ⟨2117, 2119, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_336 :
    b6r3a_05b_evBoxOk 4 ⟨2119, 2121, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_337 :
    b6r3a_05b_evBoxOk 4 ⟨2121, 2123, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_338 :
    b6r3a_05b_evBoxOk 4 ⟨2123, 2125, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_339 :
    b6r3a_05b_evBoxOk 4 ⟨2125, 2127, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_340 :
    b6r3a_05b_evBoxOk 4 ⟨2127, 2129, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_341 :
    b6r3a_05b_evBoxOk 4 ⟨2129, 2131, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_342 :
    b6r3a_05b_evBoxOk 4 ⟨2131, 2133, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_343 :
    b6r3a_05b_evBoxOk 4 ⟨2133, 2135, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_344 :
    b6r3a_05b_evBoxOk 4 ⟨2135, 2137, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_345 :
    b6r3a_05b_evBoxOk 4 ⟨2137, 2139, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_346 :
    b6r3a_05b_evBoxOk 4 ⟨2139, 2141, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_347 :
    b6r3a_05b_evBoxOk 4 ⟨2141, 2143, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_348 :
    b6r3a_05b_evBoxOk 4 ⟨2143, 2145, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_349 :
    b6r3a_05b_evBoxOk 4 ⟨2145, 2147, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_350 :
    b6r3a_05b_evBoxOk 4 ⟨2147, 2149, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_351 :
    b6r3a_05b_evBoxOk 4 ⟨2149, 2151, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_352 :
    b6r3a_05b_evBoxOk 4 ⟨2151, 2153, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_353 :
    b6r3a_05b_evBoxOk 4 ⟨2153, 2155, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_354 :
    b6r3a_05b_evBoxOk 4 ⟨2155, 2157, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_355 :
    b6r3a_05b_evBoxOk 4 ⟨2157, 2159, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_356 :
    b6r3a_05b_evBoxOk 4 ⟨2159, 2163, 256, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_357 :
    b6r3a_05b_evBoxOk 4 ⟨2163, 2167, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_358 :
    b6r3a_05b_evBoxOk 4 ⟨2167, 2171, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_359 :
    b6r3a_05b_evBoxOk 4 ⟨2171, 2175, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_360 :
    b6r3a_05b_evBoxOk 4 ⟨2175, 2179, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_361 :
    b6r3a_05b_evBoxOk 4 ⟨2179, 2183, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_362 :
    b6r3a_05b_evBoxOk 4 ⟨2183, 2187, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_363 :
    b6r3a_05b_evBoxOk 4 ⟨2187, 2191, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_364 :
    b6r3a_05b_evBoxOk 4 ⟨2191, 2195, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_365 :
    b6r3a_05b_evBoxOk 4 ⟨2195, 2199, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_366 :
    b6r3a_05b_evBoxOk 4 ⟨2199, 2203, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_367 :
    b6r3a_05b_evBoxOk 4 ⟨2203, 2207, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_368 :
    b6r3a_05b_evBoxOk 4 ⟨2207, 2211, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_369 :
    b6r3a_05b_evBoxOk 4 ⟨2211, 2215, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_370 :
    b6r3a_05b_evBoxOk 4 ⟨2215, 2219, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_371 :
    b6r3a_05b_evBoxOk 4 ⟨2219, 2223, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_372 :
    b6r3a_05b_evBoxOk 4 ⟨2223, 2227, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_373 :
    b6r3a_05b_evBoxOk 4 ⟨2227, 2231, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_374 :
    b6r3a_05b_evBoxOk 4 ⟨2231, 2235, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_375 :
    b6r3a_05b_evBoxOk 4 ⟨2235, 2239, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_376 :
    b6r3a_05b_evBoxOk 4 ⟨2239, 2243, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_377 :
    b6r3a_05b_evBoxOk 4 ⟨2243, 2247, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_378 :
    b6r3a_05b_evBoxOk 4 ⟨2247, 2251, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_379 :
    b6r3a_05b_evBoxOk 4 ⟨2251, 2255, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_380 :
    b6r3a_05b_evBoxOk 4 ⟨2255, 2259, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_381 :
    b6r3a_05b_evBoxOk 4 ⟨2259, 2263, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_382 :
    b6r3a_05b_evBoxOk 4 ⟨2263, 2267, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_383 :
    b6r3a_05b_evBoxOk 4 ⟨2267, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_384 :
    b6r3a_05b_evBoxOk 4 ⟨2271, 2275, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_385 :
    b6r3a_05b_evBoxOk 4 ⟨2275, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_386 :
    b6r3a_05b_evBoxOk 4 ⟨2279, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_387 :
    b6r3a_05b_evBoxOk 4 ⟨2283, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_388 :
    b6r3a_05b_evBoxOk 4 ⟨2287, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_389 :
    b6r3a_05b_evBoxOk 4 ⟨2291, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_390 :
    b6r3a_05b_evBoxOk 4 ⟨2295, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_391 :
    b6r3a_05b_evBoxOk 4 ⟨2299, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_392 :
    b6r3a_05b_evBoxOk 4 ⟨2303, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_393 :
    b6r3a_05b_evBoxOk 4 ⟨2307, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_394 :
    b6r3a_05b_evBoxOk 4 ⟨2311, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_395 :
    b6r3a_05b_evBoxOk 4 ⟨2315, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_396 :
    b6r3a_05b_evBoxOk 4 ⟨2319, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_397 :
    b6r3a_05b_evBoxOk 4 ⟨2323, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_398 :
    b6r3a_05b_evBoxOk 4 ⟨2327, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_399 :
    b6r3a_05b_evBoxOk 4 ⟨2331, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_400 :
    b6r3a_05b_evBoxOk 4 ⟨2335, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_401 :
    b6r3a_05b_evBoxOk 4 ⟨2339, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_402 :
    b6r3a_05b_evBoxOk 4 ⟨2343, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_403 :
    b6r3a_05b_evBoxOk 4 ⟨2347, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_404 :
    b6r3a_05b_evBoxOk 4 ⟨2351, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_405 :
    b6r3a_05b_evBoxOk 4 ⟨2355, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_406 :
    b6r3a_05b_evBoxOk 4 ⟨2359, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_407 :
    b6r3a_05b_evBoxOk 4 ⟨2363, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_408 :
    b6r3a_05b_evBoxOk 4 ⟨2367, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_409 :
    b6r3a_05b_evBoxOk 4 ⟨2371, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_410 :
    b6r3a_05b_evBoxOk 4 ⟨2375, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_411 :
    b6r3a_05b_evBoxOk 4 ⟨2379, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_412 :
    b6r3a_05b_evBoxOk 4 ⟨2383, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_413 :
    b6r3a_05b_evBoxOk 4 ⟨2387, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_414 :
    b6r3a_05b_evBoxOk 4 ⟨2391, 2395, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_415 :
    b6r3a_05b_evBoxOk 4 ⟨2395, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_416 :
    b6r3a_05b_evBoxOk 4 ⟨2399, 2403, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_417 :
    b6r3a_05b_evBoxOk 4 ⟨2403, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_418 :
    b6r3a_05b_evBoxOk 4 ⟨2407, 2411, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_419 :
    b6r3a_05b_evBoxOk 4 ⟨2411, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_420 :
    b6r3a_05b_evBoxOk 4 ⟨2415, 2419, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_421 :
    b6r3a_05b_evBoxOk 4 ⟨2419, 2423, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_422 :
    b6r3a_05b_evBoxOk 4 ⟨2423, 2427, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_423 :
    b6r3a_05b_evBoxOk 4 ⟨2427, 2431, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_424 :
    b6r3a_05b_evBoxOk 4 ⟨2431, 2435, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_425 :
    b6r3a_05b_evBoxOk 4 ⟨2435, 2439, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_426 :
    b6r3a_05b_evBoxOk 4 ⟨2439, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_427 :
    b6r3a_05b_evBoxOk 4 ⟨2443, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_428 :
    b6r3a_05b_evBoxOk 4 ⟨2447, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_429 :
    b6r3a_05b_evBoxOk 4 ⟨2451, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_430 :
    b6r3a_05b_evBoxOk 4 ⟨2455, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_431 :
    b6r3a_05b_evBoxOk 4 ⟨2459, 2463, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_432 :
    b6r3a_05b_evBoxOk 4 ⟨2463, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_433 :
    b6r3a_05b_evBoxOk 4 ⟨2467, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_434 :
    b6r3a_05b_evBoxOk 4 ⟨2471, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_435 :
    b6r3a_05b_evBoxOk 4 ⟨2475, 2479, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_436 :
    b6r3a_05b_evBoxOk 4 ⟨2479, 2483, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_437 :
    b6r3a_05b_evBoxOk 4 ⟨2483, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_438 :
    b6r3a_05b_evBoxOk 4 ⟨2487, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_439 :
    b6r3a_05b_evBoxOk 4 ⟨2491, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_440 :
    b6r3a_05b_evBoxOk 4 ⟨2495, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_441 :
    b6r3a_05b_evBoxOk 4 ⟨2499, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_442 :
    b6r3a_05b_evBoxOk 4 ⟨2503, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_443 :
    b6r3a_05b_evBoxOk 4 ⟨2507, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_444 :
    b6r3a_05b_evBoxOk 4 ⟨2511, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_445 :
    b6r3a_05b_evBoxOk 4 ⟨2515, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_446 :
    b6r3a_05b_evBoxOk 4 ⟨2519, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_447 :
    b6r3a_05b_evBoxOk 4 ⟨2523, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_448 :
    b6r3a_05b_evBoxOk 4 ⟨2527, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_449 :
    b6r3a_05b_evBoxOk 4 ⟨2531, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_450 :
    b6r3a_05b_evBoxOk 4 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_451 :
    b6r3a_05b_evBoxOk 4 ⟨2539, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_452 :
    b6r3a_05b_evBoxOk 4 ⟨2543, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_453 :
    b6r3a_05b_evBoxOk 4 ⟨2547, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_454 :
    b6r3a_05b_evBoxOk 4 ⟨2551, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_455 :
    b6r3a_05b_evBoxOk 4 ⟨2555, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_456 :
    b6r3a_05b_evBoxOk 4 ⟨2559, 2563, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_457 :
    b6r3a_05b_evBoxOk 4 ⟨2563, 2567, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_458 :
    b6r3a_05b_evBoxOk 4 ⟨2567, 2571, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_459 :
    b6r3a_05b_evBoxOk 4 ⟨2571, 2573, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_460 :
    b6r3a_05b_evBoxOk 4 ⟨2573, 2575, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_461 :
    b6r3a_05b_evBoxOk 4 ⟨2575, 2577, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_462 :
    b6r3a_05b_evBoxOk 4 ⟨2577, 2579, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_463 :
    b6r3a_05b_evBoxOk 4 ⟨2579, 2581, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_464 :
    b6r3a_05b_evBoxOk 4 ⟨2581, 2583, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_465 :
    b6r3a_05b_evBoxOk 4 ⟨2583, 2585, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_466 :
    b6r3a_05b_evBoxOk 4 ⟨2585, 2587, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_467 :
    b6r3a_05b_evBoxOk 4 ⟨2587, 2589, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_468 :
    b6r3a_05b_evBoxOk 4 ⟨2589, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_469 :
    b6r3a_05b_evBoxOk 4 ⟨2591, 2593, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_470 :
    b6r3a_05b_evBoxOk 4 ⟨2593, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_471 :
    b6r3a_05b_evBoxOk 4 ⟨2595, 2597, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_472 :
    b6r3a_05b_evBoxOk 4 ⟨2597, 2599, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_473 :
    b6r3a_05b_evBoxOk 4 ⟨2599, 2601, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_474 :
    b6r3a_05b_evBoxOk 4 ⟨2601, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_475 :
    b6r3a_05b_evBoxOk 4 ⟨2603, 2605, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_476 :
    b6r3a_05b_evBoxOk 4 ⟨2605, 2607, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_477 :
    b6r3a_05b_evBoxOk 4 ⟨2607, 2609, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_478 :
    b6r3a_05b_evBoxOk 4 ⟨2609, 2611, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_479 :
    b6r3a_05b_evBoxOk 4 ⟨2611, 2613, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_480 :
    b6r3a_05b_evBoxOk 4 ⟨2613, 2615, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_481 :
    b6r3a_05b_evBoxOk 4 ⟨2615, 2617, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_482 :
    b6r3a_05b_evBoxOk 4 ⟨2617, 2619, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_483 :
    b6r3a_05b_evBoxOk 4 ⟨2619, 2621, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_484 :
    b6r3a_05b_evBoxOk 4 ⟨2621, 2623, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_485 :
    b6r3a_05b_evBoxOk 4 ⟨2623, 2625, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_486 :
    b6r3a_05b_evBoxOk 4 ⟨2625, 2627, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_487 :
    b6r3a_05b_evBoxOk 4 ⟨2627, 2629, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_488 :
    b6r3a_05b_evBoxOk 4 ⟨2629, 2631, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_489 :
    b6r3a_05b_evBoxOk 4 ⟨2631, 2633, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_490 :
    b6r3a_05b_evBoxOk 4 ⟨2633, 2635, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_491 :
    b6r3a_05b_evBoxOk 4 ⟨2635, 2637, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_492 :
    b6r3a_05b_evBoxOk 4 ⟨2637, 2639, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_493 :
    b6r3a_05b_evBoxOk 4 ⟨2639, 2641, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_494 :
    b6r3a_05b_evBoxOk 4 ⟨2641, 2643, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_495 :
    b6r3a_05b_evBoxOk 4 ⟨2643, 2645, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_496 :
    b6r3a_05b_evBoxOk 4 ⟨2645, 2647, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_497 :
    b6r3a_05b_evBoxOk 4 ⟨2647, 2649, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_498 :
    b6r3a_05b_evBoxOk 4 ⟨2649, 2651, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_499 :
    b6r3a_05b_evBoxOk 4 ⟨2651, 2653, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_500 :
    b6r3a_05b_evBoxOk 4 ⟨2653, 2655, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_501 :
    b6r3a_05b_evBoxOk 4 ⟨2655, 2659, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_502 :
    b6r3a_05b_evBoxOk 4 ⟨2659, 2663, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_503 :
    b6r3a_05b_evBoxOk 4 ⟨2663, 2667, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_504 :
    b6r3a_05b_evBoxOk 4 ⟨2667, 2671, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_505 :
    b6r3a_05b_evBoxOk 4 ⟨2671, 2675, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_506 :
    b6r3a_05b_evBoxOk 4 ⟨2675, 2679, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_507 :
    b6r3a_05b_evBoxOk 4 ⟨2679, 2683, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_508 :
    b6r3a_05b_evBoxOk 4 ⟨2683, 2687, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_509 :
    b6r3a_05b_evBoxOk 4 ⟨2687, 2691, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_510 :
    b6r3a_05b_evBoxOk 4 ⟨2691, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_511 :
    b6r3a_05b_evBoxOk 4 ⟨2695, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_512 :
    b6r3a_05b_evBoxOk 4 ⟨2699, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_513 :
    b6r3a_05b_evBoxOk 4 ⟨2703, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_514 :
    b6r3a_05b_evBoxOk 4 ⟨2707, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_515 :
    b6r3a_05b_evBoxOk 4 ⟨2711, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_516 :
    b6r3a_05b_evBoxOk 4 ⟨2715, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_517 :
    b6r3a_05b_evBoxOk 4 ⟨2719, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_518 :
    b6r3a_05b_evBoxOk 4 ⟨2723, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_519 :
    b6r3a_05b_evBoxOk 4 ⟨2727, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_520 :
    b6r3a_05b_evBoxOk 4 ⟨2731, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_521 :
    b6r3a_05b_evBoxOk 4 ⟨2735, 2743, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_522 :
    b6r3a_05b_evBoxOk 4 ⟨2743, 2751, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_523 :
    b6r3a_05b_evBoxOk 4 ⟨2751, 2759, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_524 :
    b6r3a_05b_evBoxOk 4 ⟨2759, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_525 :
    b6r3a_05b_evBoxOk 4 ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_526 :
    b6r3a_05b_evBoxOk 4 ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_527 :
    b6r3a_05b_evBoxOk 4 ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_528 :
    b6r3a_05b_evBoxOk 4 ⟨2791, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_529 :
    b6r3a_05b_evBoxOk 4 ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_530 :
    b6r3a_05b_evBoxOk 4 ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_531 :
    b6r3a_05b_evBoxOk 4 ⟨2815, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_532 :
    b6r3a_05b_evBoxOk 4 ⟨2823, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_533 :
    b6r3a_05b_evBoxOk 4 ⟨2831, 2839, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_534 :
    b6r3a_05b_evBoxOk 4 ⟨2839, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_535 :
    b6r3a_05b_evBoxOk 4 ⟨2847, 2855, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_536 :
    b6r3a_05b_evBoxOk 4 ⟨2855, 2863, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_537 :
    b6r3a_05b_evBoxOk 4 ⟨2863, 2871, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_538 :
    b6r3a_05b_evBoxOk 4 ⟨2871, 2879, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_539 :
    b6r3a_05b_evBoxOk 4 ⟨2879, 2887, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_540 :
    b6r3a_05b_evBoxOk 4 ⟨2887, 2895, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_541 :
    b6r3a_05b_evBoxOk 4 ⟨2895, 2911, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_542 :
    b6r3a_05b_evBoxOk 4 ⟨2911, 2927, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_543 :
    b6r3a_05b_evBoxOk 4 ⟨2927, 2943, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_544 :
    b6r3a_05b_evBoxOk 4 ⟨2943, 2959, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_545 :
    b6r3a_05b_evBoxOk 4 ⟨2959, 2975, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_546 :
    b6r3a_05b_evBoxOk 4 ⟨2975, 2991, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_547 :
    b6r3a_05b_evBoxOk 4 ⟨2991, 3007, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_548 :
    b6r3a_05b_evBoxOk 4 ⟨3007, 3023, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_549 :
    b6r3a_05b_evBoxOk 4 ⟨3023, 3039, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_550 :
    b6r3a_05b_evBoxOk 4 ⟨3039, 3055, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_551 :
    b6r3a_05b_evBoxOk 4 ⟨3055, 3071, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_552 :
    b6r3a_05b_evBoxOk 4 ⟨3071, 3087, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_553 :
    b6r3a_05b_evBoxOk 4 ⟨3087, 3103, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_554 :
    b6r3a_05b_evBoxOk 4 ⟨3103, 3119, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_555 :
    b6r3a_05b_evBoxOk 4 ⟨3119, 3135, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_556 :
    b6r3a_05b_evBoxOk 4 ⟨3135, 3151, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_557 :
    b6r3a_05b_evBoxOk 4 ⟨3151, 3167, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_558 :
    b6r3a_05b_evBoxOk 4 ⟨3167, 3183, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_559 :
    b6r3a_05b_evBoxOk 4 ⟨3183, 3199, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_560 :
    b6r3a_05b_evBoxOk 4 ⟨3199, 3231, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_561 :
    b6r3a_05b_evBoxOk 4 ⟨3231, 3263, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_562 :
    b6r3a_05b_evBoxOk 4 ⟨3263, 3295, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_563 :
    b6r3a_05b_evBoxOk 4 ⟨3295, 3327, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_564 :
    b6r3a_05b_evBoxOk 4 ⟨3327, 3359, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_565 :
    b6r3a_05b_evBoxOk 4 ⟨3359, 3391, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_566 :
    b6r3a_05b_evBoxOk 4 ⟨3391, 3423, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_567 :
    b6r3a_05b_evBoxOk 4 ⟨3423, 3455, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_568 :
    b6r3a_05b_evBoxOk 4 ⟨3455, 3487, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_569 :
    b6r3a_05b_evBoxOk 4 ⟨3487, 3519, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_570 :
    b6r3a_05b_evBoxOk 4 ⟨3519, 3551, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_571 :
    b6r3a_05b_evBoxOk 4 ⟨3551, 3583, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_572 :
    b6r3a_05b_evBoxOk 4 ⟨3583, 3615, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_573 :
    b6r3a_05b_evBoxOk 4 ⟨3615, 3647, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_574 :
    b6r3a_05b_evBoxOk 4 ⟨3647, 3679, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_575 :
    b6r3a_05b_evBoxOk 4 ⟨3679, 3711, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_576 :
    b6r3a_05b_evBoxOk 4 ⟨3711, 3743, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_577 :
    b6r3a_05b_evBoxOk 4 ⟨3743, 3775, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_578 :
    b6r3a_05b_evBoxOk 4 ⟨3775, 3839, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_579 :
    b6r3a_05b_evBoxOk 4 ⟨3839, 3903, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_580 :
    b6r3a_05b_evBoxOk 4 ⟨3903, 3967, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_581 :
    b6r3a_05b_evBoxOk 4 ⟨3967, 4031, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_582 :
    b6r3a_05b_evBoxOk 4 ⟨4031, 4095, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_583 :
    b6r3a_05b_evBoxOk 4 ⟨4095, 4159, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_584 :
    b6r3a_05b_evBoxOk 4 ⟨4159, 4223, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_585 :
    b6r3a_05b_evBoxOk 4 ⟨4223, 4287, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_586 :
    b6r3a_05b_evBoxOk 4 ⟨4287, 4351, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_587 :
    b6r3a_05b_evBoxOk 4 ⟨4351, 4415, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_588 :
    b6r3a_05b_evBoxOk 4 ⟨4415, 4479, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_589 :
    b6r3a_05b_evBoxOk 4 ⟨4479, 4543, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_590 :
    b6r3a_05b_evBoxOk 4 ⟨4543, 4607, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_591 :
    b6r3a_05b_evBoxOk 4 ⟨4607, 4671, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_592 :
    b6r3a_05b_evBoxOk 4 ⟨4671, 4735, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_593 :
    b6r3a_05b_evBoxOk 4 ⟨4735, 4799, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_594 :
    b6r3a_05b_evBoxOk 4 ⟨4799, 4863, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_595 :
    b6r3a_05b_evBoxOk 4 ⟨4863, 4927, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_596 :
    b6r3a_05b_evBoxOk 4 ⟨4927, 5055, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_597 :
    b6r3a_05b_evBoxOk 4 ⟨5055, 5183, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_598 :
    b6r3a_05b_evBoxOk 4 ⟨5183, 5311, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_599 :
    b6r3a_05b_evBoxOk 4 ⟨5311, 5439, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_600 :
    b6r3a_05b_evBoxOk 4 ⟨5439, 5567, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_601 :
    b6r3a_05b_evBoxOk 4 ⟨5567, 5695, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_602 :
    b6r3a_05b_evBoxOk 4 ⟨5695, 5823, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_603 :
    b6r3a_05b_evBoxOk 4 ⟨5823, 5951, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_604 :
    b6r3a_05b_evBoxOk 4 ⟨5951, 6079, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_605 :
    b6r3a_05b_evBoxOk 4 ⟨6079, 6207, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_606 :
    b6r3a_05b_evBoxOk 4 ⟨6207, 6335, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_607 :
    b6r3a_05b_evBoxOk 4 ⟨6335, 6463, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_608 :
    b6r3a_05b_evBoxOk 4 ⟨6463, 6591, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_609 :
    b6r3a_05b_evBoxOk 4 ⟨6591, 6719, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_610 :
    b6r3a_05b_evBoxOk 4 ⟨6719, 6847, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_611 :
    b6r3a_05b_evBoxOk 4 ⟨6847, 6975, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_612 :
    b6r3a_05b_evBoxOk 4 ⟨6975, 7103, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_613 :
    b6r3a_05b_evBoxOk 4 ⟨7103, 7231, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_614 :
    b6r3a_05b_evBoxOk 4 ⟨7231, 7359, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_615 :
    b6r3a_05b_evBoxOk 4 ⟨7359, 7615, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_616 :
    b6r3a_05b_evBoxOk 4 ⟨7615, 7871, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_617 :
    b6r3a_05b_evBoxOk 4 ⟨7871, 8127, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_618 :
    b6r3a_05b_evBoxOk 4 ⟨8127, 8383, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_619 :
    b6r3a_05b_evBoxOk 4 ⟨8383, 8639, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_620 :
    b6r3a_05b_evBoxOk 4 ⟨8639, 8895, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_621 :
    b6r3a_05b_evBoxOk 4 ⟨8895, 9151, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_622 :
    b6r3a_05b_evBoxOk 4 ⟨9151, 9407, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_623 :
    b6r3a_05b_evBoxOk 4 ⟨9407, 9663, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_624 :
    b6r3a_05b_evBoxOk 4 ⟨9663, 9919, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_625 :
    b6r3a_05b_evBoxOk 4 ⟨9919, 10175, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_626 :
    b6r3a_05b_evBoxOk 4 ⟨10175, 10431, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_627 :
    b6r3a_05b_evBoxOk 4 ⟨10431, 10687, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_628 :
    b6r3a_05b_evBoxOk 4 ⟨10687, 10943, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_629 :
    b6r3a_05b_evBoxOk 4 ⟨10943, 11199, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_630 :
    b6r3a_05b_evBoxOk 4 ⟨11199, 11455, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_631 :
    b6r3a_05b_evBoxOk 4 ⟨11455, 11711, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_632 :
    b6r3a_05b_evBoxOk 4 ⟨11711, 11967, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_633 :
    b6r3a_05b_evBoxOk 4 ⟨11967, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      1393 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      5 1 (b6r3a_05b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_59 <|
  hr
private theorem b6r3a_05b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      391 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      1393 256 (b6r3a_05b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_119 <|
  hr
private theorem b6r3a_05b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      1876 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      391 64 (b6r3a_05b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_179 <|
  hr
private theorem b6r3a_05b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      1967 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      1876 256 (b6r3a_05b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_239 <|
  hr
private theorem b6r3a_05b_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      2068 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      1967 256 (b6r3a_05b_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_299 <|
  hr
private theorem b6r3a_05b_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      2175 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      2068 256 (b6r3a_05b_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_359 <|
  hr
private theorem b6r3a_05b_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      2415 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      2175 256 (b6r3a_05b_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_419 <|
  hr
private theorem b6r3a_05b_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      2613 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      2415 256 (b6r3a_05b_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_479 <|
  hr
private theorem b6r3a_05b_ev4_ok_s8 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      2887 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      2613 256 (b6r3a_05b_ev4_boxes_c8 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_516 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_517 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_518 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_519 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_520 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_521 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_522 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_523 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_524 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_525 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_526 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_527 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_528 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_529 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_530 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_531 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_532 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_533 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_534 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_535 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_536 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_537 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_538 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_539 <|
  hr
private theorem b6r3a_05b_ev4_ok_s9 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      5439 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      2887 256 (b6r3a_05b_ev4_boxes_c9 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_540 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_541 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_542 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_543 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_544 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_545 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_546 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_547 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_548 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_549 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_550 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_551 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_552 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_553 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_554 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_555 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_556 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_557 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_558 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_559 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_560 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_561 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_562 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_563 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_564 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_565 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_566 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_567 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_568 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_569 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_570 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_571 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_572 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_573 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_574 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_575 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_576 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_577 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_578 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_579 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_580 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_581 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_582 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_583 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_584 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_585 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_586 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_587 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_588 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_589 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_590 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_591 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_592 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_593 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_594 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_595 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_596 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_597 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_598 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_599 <|
  hr
private theorem b6r3a_05b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      5439 256 b6r3a_05b_ev4_boxes_c10 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_600 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_601 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_602 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_603 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_604 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_605 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_606 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_607 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_608 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_609 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_610 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_611 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_612 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_613 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_614 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_615 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_616 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_617 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_618 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_619 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_620 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_621 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_622 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_623 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_624 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_625 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_626 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_627 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_628 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_629 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_630 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_631 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_632 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_ev4_633 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r3a_05b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_m11 b6r3a_05b_m12 b6r3a_05b_m22
      b6r3a_05b_m11Col b6r3a_05b_m12Col b6r3a_05b_m22Col
      b6r3a_05b_hsI b6r3a_05b_hσI b6r3a_05b_heI
      4 48 1
      5 1 b6r3a_05b_ev4_boxes = true :=
  b6r3a_05b_ev4_ok_s0 <|
  b6r3a_05b_ev4_ok_s1 <|
  b6r3a_05b_ev4_ok_s2 <|
  b6r3a_05b_ev4_ok_s3 <|
  b6r3a_05b_ev4_ok_s4 <|
  b6r3a_05b_ev4_ok_s5 <|
  b6r3a_05b_ev4_ok_s6 <|
  b6r3a_05b_ev4_ok_s7 <|
  b6r3a_05b_ev4_ok_s8 <|
  b6r3a_05b_ev4_ok_s9 <|
  b6r3a_05b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
