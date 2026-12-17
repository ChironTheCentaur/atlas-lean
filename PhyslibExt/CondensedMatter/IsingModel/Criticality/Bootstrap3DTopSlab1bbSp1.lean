/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1bbCore

/-!
# Single-Correlator Spinning Continuum Chunk 1 for `[0.518225, 0.5184] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `top_1bb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1bb_sp4_0 :
    top_1bb_boxOk 4 ⟨2560, 2561, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_1 :
    top_1bb_boxOk 4 ⟨2561, 2562, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_2 :
    top_1bb_boxOk 4 ⟨1281, 1282, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_3 :
    top_1bb_boxOk 4 ⟨1282, 1283, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_4 :
    top_1bb_boxOk 4 ⟨1283, 1284, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_5 :
    top_1bb_boxOk 4 ⟨1284, 1285, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_6 :
    top_1bb_boxOk 4 ⟨1285, 1286, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_7 :
    top_1bb_boxOk 4 ⟨1286, 1287, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_8 :
    top_1bb_boxOk 4 ⟨1287, 1288, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_9 :
    top_1bb_boxOk 4 ⟨644, 645, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_10 :
    top_1bb_boxOk 4 ⟨645, 646, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_11 :
    top_1bb_boxOk 4 ⟨646, 647, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_12 :
    top_1bb_boxOk 4 ⟨647, 648, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_13 :
    top_1bb_boxOk 4 ⟨648, 649, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_14 :
    top_1bb_boxOk 4 ⟨649, 650, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_15 :
    top_1bb_boxOk 4 ⟨650, 651, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_16 :
    top_1bb_boxOk 4 ⟨651, 652, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_17 :
    top_1bb_boxOk 4 ⟨652, 653, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_18 :
    top_1bb_boxOk 4 ⟨653, 654, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_19 :
    top_1bb_boxOk 4 ⟨654, 655, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_20 :
    top_1bb_boxOk 4 ⟨655, 656, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_21 :
    top_1bb_boxOk 4 ⟨656, 657, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_22 :
    top_1bb_boxOk 4 ⟨657, 658, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_23 :
    top_1bb_boxOk 4 ⟨658, 659, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_24 :
    top_1bb_boxOk 4 ⟨659, 660, 128, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_25 :
    top_1bb_boxOk 4 ⟨1320, 1321, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_26 :
    top_1bb_boxOk 4 ⟨1321, 1322, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_27 :
    top_1bb_boxOk 4 ⟨1322, 1323, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_28 :
    top_1bb_boxOk 4 ⟨1323, 1324, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_29 :
    top_1bb_boxOk 4 ⟨1324, 1325, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_30 :
    top_1bb_boxOk 4 ⟨1325, 1326, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_31 :
    top_1bb_boxOk 4 ⟨1326, 1327, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_32 :
    top_1bb_boxOk 4 ⟨1327, 1328, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_33 :
    top_1bb_boxOk 4 ⟨1328, 1329, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_34 :
    top_1bb_boxOk 4 ⟨1329, 1330, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_35 :
    top_1bb_boxOk 4 ⟨1330, 1331, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_36 :
    top_1bb_boxOk 4 ⟨1331, 1332, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_37 :
    top_1bb_boxOk 4 ⟨1332, 1333, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_38 :
    top_1bb_boxOk 4 ⟨1333, 1334, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_39 :
    top_1bb_boxOk 4 ⟨1334, 1335, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_40 :
    top_1bb_boxOk 4 ⟨1335, 1336, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_41 :
    top_1bb_boxOk 4 ⟨1336, 1337, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_42 :
    top_1bb_boxOk 4 ⟨1337, 1338, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_43 :
    top_1bb_boxOk 4 ⟨1338, 1339, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_44 :
    top_1bb_boxOk 4 ⟨1339, 1340, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_45 :
    top_1bb_boxOk 4 ⟨1340, 1341, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_46 :
    top_1bb_boxOk 4 ⟨1341, 1342, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_47 :
    top_1bb_boxOk 4 ⟨1342, 1343, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_48 :
    top_1bb_boxOk 4 ⟨1343, 1344, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_49 :
    top_1bb_boxOk 4 ⟨1344, 1345, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_50 :
    top_1bb_boxOk 4 ⟨1345, 1346, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_51 :
    top_1bb_boxOk 4 ⟨1346, 1347, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_52 :
    top_1bb_boxOk 4 ⟨1347, 1348, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_53 :
    top_1bb_boxOk 4 ⟨1348, 1349, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_54 :
    top_1bb_boxOk 4 ⟨1349, 1350, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_55 :
    top_1bb_boxOk 4 ⟨1350, 1351, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_56 :
    top_1bb_boxOk 4 ⟨1351, 1352, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_57 :
    top_1bb_boxOk 4 ⟨1352, 1353, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_58 :
    top_1bb_boxOk 4 ⟨1353, 1354, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_59 :
    top_1bb_boxOk 4 ⟨1354, 1355, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_60 :
    top_1bb_boxOk 4 ⟨1355, 1356, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_61 :
    top_1bb_boxOk 4 ⟨678, 679, 128, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_62 :
    top_1bb_boxOk 4 ⟨679, 680, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_63 :
    top_1bb_boxOk 4 ⟨680, 681, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_64 :
    top_1bb_boxOk 4 ⟨681, 682, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_65 :
    top_1bb_boxOk 4 ⟨682, 683, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_66 :
    top_1bb_boxOk 4 ⟨683, 684, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_67 :
    top_1bb_boxOk 4 ⟨684, 685, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_68 :
    top_1bb_boxOk 4 ⟨685, 686, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_69 :
    top_1bb_boxOk 4 ⟨686, 687, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_70 :
    top_1bb_boxOk 4 ⟨687, 688, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_71 :
    top_1bb_boxOk 4 ⟨688, 689, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_72 :
    top_1bb_boxOk 4 ⟨689, 690, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_73 :
    top_1bb_boxOk 4 ⟨690, 691, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_74 :
    top_1bb_boxOk 4 ⟨691, 692, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_75 :
    top_1bb_boxOk 4 ⟨692, 693, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_76 :
    top_1bb_boxOk 4 ⟨693, 694, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_77 :
    top_1bb_boxOk 4 ⟨694, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_78 :
    top_1bb_boxOk 4 ⟨695, 696, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_79 :
    top_1bb_boxOk 4 ⟨696, 697, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_80 :
    top_1bb_boxOk 4 ⟨697, 698, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_81 :
    top_1bb_boxOk 4 ⟨349, 350, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_82 :
    top_1bb_boxOk 4 ⟨350, 351, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_83 :
    top_1bb_boxOk 4 ⟨351, 352, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_84 :
    top_1bb_boxOk 4 ⟨352, 353, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_85 :
    top_1bb_boxOk 4 ⟨353, 354, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_86 :
    top_1bb_boxOk 4 ⟨354, 355, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_87 :
    top_1bb_boxOk 4 ⟨355, 356, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_88 :
    top_1bb_boxOk 4 ⟨356, 357, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_89 :
    top_1bb_boxOk 4 ⟨357, 358, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_90 :
    top_1bb_boxOk 4 ⟨358, 359, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_91 :
    top_1bb_boxOk 4 ⟨359, 360, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_92 :
    top_1bb_boxOk 4 ⟨360, 361, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_93 :
    top_1bb_boxOk 4 ⟨361, 362, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_94 :
    top_1bb_boxOk 4 ⟨362, 363, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_95 :
    top_1bb_boxOk 4 ⟨363, 364, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_96 :
    top_1bb_boxOk 4 ⟨364, 365, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_97 :
    top_1bb_boxOk 4 ⟨365, 366, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_98 :
    top_1bb_boxOk 4 ⟨366, 367, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_99 :
    top_1bb_boxOk 4 ⟨367, 368, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_100 :
    top_1bb_boxOk 4 ⟨368, 369, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_101 :
    top_1bb_boxOk 4 ⟨369, 370, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_102 :
    top_1bb_boxOk 4 ⟨370, 371, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_103 :
    top_1bb_boxOk 4 ⟨371, 372, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_104 :
    top_1bb_boxOk 4 ⟨372, 373, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_105 :
    top_1bb_boxOk 4 ⟨373, 374, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_106 :
    top_1bb_boxOk 4 ⟨374, 375, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_107 :
    top_1bb_boxOk 4 ⟨375, 377, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_108 :
    top_1bb_boxOk 4 ⟨377, 379, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_109 :
    top_1bb_boxOk 4 ⟨379, 381, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_110 :
    top_1bb_boxOk 4 ⟨381, 383, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_111 :
    top_1bb_boxOk 4 ⟨383, 385, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_112 :
    top_1bb_boxOk 4 ⟨385, 387, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_113 :
    top_1bb_boxOk 4 ⟨387, 389, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_114 :
    top_1bb_boxOk 4 ⟨389, 391, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_115 :
    top_1bb_boxOk 4 ⟨391, 393, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_116 :
    top_1bb_boxOk 4 ⟨393, 395, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_117 :
    top_1bb_boxOk 4 ⟨395, 397, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_118 :
    top_1bb_boxOk 4 ⟨397, 399, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_119 :
    top_1bb_boxOk 4 ⟨399, 401, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_120 :
    top_1bb_boxOk 4 ⟨401, 403, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_121 :
    top_1bb_boxOk 4 ⟨403, 405, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_122 :
    top_1bb_boxOk 4 ⟨405, 407, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_123 :
    top_1bb_boxOk 4 ⟨407, 409, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_124 :
    top_1bb_boxOk 4 ⟨409, 411, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_125 :
    top_1bb_boxOk 4 ⟨411, 413, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_126 :
    top_1bb_boxOk 4 ⟨413, 415, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_127 :
    top_1bb_boxOk 4 ⟨415, 417, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_128 :
    top_1bb_boxOk 4 ⟨417, 419, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_129 :
    top_1bb_boxOk 4 ⟨419, 421, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_130 :
    top_1bb_boxOk 4 ⟨421, 423, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_131 :
    top_1bb_boxOk 4 ⟨423, 425, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_132 :
    top_1bb_boxOk 4 ⟨425, 427, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_133 :
    top_1bb_boxOk 4 ⟨427, 429, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_134 :
    top_1bb_boxOk 4 ⟨429, 431, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_135 :
    top_1bb_boxOk 4 ⟨431, 433, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_136 :
    top_1bb_boxOk 4 ⟨433, 435, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_137 :
    top_1bb_boxOk 4 ⟨435, 437, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_138 :
    top_1bb_boxOk 4 ⟨437, 439, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_139 :
    top_1bb_boxOk 4 ⟨439, 441, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_140 :
    top_1bb_boxOk 4 ⟨441, 443, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_141 :
    top_1bb_boxOk 4 ⟨443, 445, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_142 :
    top_1bb_boxOk 4 ⟨445, 447, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_143 :
    top_1bb_boxOk 4 ⟨447, 449, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_144 :
    top_1bb_boxOk 4 ⟨449, 451, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_145 :
    top_1bb_boxOk 4 ⟨451, 453, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_146 :
    top_1bb_boxOk 4 ⟨453, 455, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_147 :
    top_1bb_boxOk 4 ⟨455, 457, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_148 :
    top_1bb_boxOk 4 ⟨457, 458, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_149 :
    top_1bb_boxOk 4 ⟨458, 459, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_150 :
    top_1bb_boxOk 4 ⟨459, 460, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_151 :
    top_1bb_boxOk 4 ⟨460, 461, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_152 :
    top_1bb_boxOk 4 ⟨461, 462, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_153 :
    top_1bb_boxOk 4 ⟨462, 463, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_154 :
    top_1bb_boxOk 4 ⟨463, 464, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_155 :
    top_1bb_boxOk 4 ⟨464, 465, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_156 :
    top_1bb_boxOk 4 ⟨465, 466, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_157 :
    top_1bb_boxOk 4 ⟨466, 467, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_158 :
    top_1bb_boxOk 4 ⟨467, 468, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_159 :
    top_1bb_boxOk 4 ⟨468, 469, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_160 :
    top_1bb_boxOk 4 ⟨469, 470, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_161 :
    top_1bb_boxOk 4 ⟨470, 471, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_162 :
    top_1bb_boxOk 4 ⟨471, 472, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_163 :
    top_1bb_boxOk 4 ⟨472, 473, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_164 :
    top_1bb_boxOk 4 ⟨473, 474, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_165 :
    top_1bb_boxOk 4 ⟨474, 475, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_166 :
    top_1bb_boxOk 4 ⟨475, 476, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_167 :
    top_1bb_boxOk 4 ⟨476, 477, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_168 :
    top_1bb_boxOk 4 ⟨477, 478, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_169 :
    top_1bb_boxOk 4 ⟨478, 479, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_170 :
    top_1bb_boxOk 4 ⟨479, 480, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_171 :
    top_1bb_boxOk 4 ⟨960, 961, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_172 :
    top_1bb_boxOk 4 ⟨961, 962, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_173 :
    top_1bb_boxOk 4 ⟨962, 963, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_174 :
    top_1bb_boxOk 4 ⟨963, 964, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_175 :
    top_1bb_boxOk 4 ⟨964, 965, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_176 :
    top_1bb_boxOk 4 ⟨965, 966, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_177 :
    top_1bb_boxOk 4 ⟨966, 967, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_178 :
    top_1bb_boxOk 4 ⟨967, 968, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_179 :
    top_1bb_boxOk 4 ⟨968, 969, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_180 :
    top_1bb_boxOk 4 ⟨969, 970, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_181 :
    top_1bb_boxOk 4 ⟨970, 971, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_182 :
    top_1bb_boxOk 4 ⟨971, 972, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_183 :
    top_1bb_boxOk 4 ⟨972, 973, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_184 :
    top_1bb_boxOk 4 ⟨973, 974, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_185 :
    top_1bb_boxOk 4 ⟨974, 975, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_186 :
    top_1bb_boxOk 4 ⟨975, 976, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_187 :
    top_1bb_boxOk 4 ⟨976, 977, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_188 :
    top_1bb_boxOk 4 ⟨977, 978, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_189 :
    top_1bb_boxOk 4 ⟨978, 979, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_190 :
    top_1bb_boxOk 4 ⟨979, 980, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_191 :
    top_1bb_boxOk 4 ⟨980, 981, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_192 :
    top_1bb_boxOk 4 ⟨981, 982, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_193 :
    top_1bb_boxOk 4 ⟨982, 983, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_194 :
    top_1bb_boxOk 4 ⟨983, 984, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_195 :
    top_1bb_boxOk 4 ⟨984, 985, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_196 :
    top_1bb_boxOk 4 ⟨985, 986, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_197 :
    top_1bb_boxOk 4 ⟨986, 987, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_198 :
    top_1bb_boxOk 4 ⟨987, 988, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_199 :
    top_1bb_boxOk 4 ⟨988, 989, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_200 :
    top_1bb_boxOk 4 ⟨989, 990, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_201 :
    top_1bb_boxOk 4 ⟨990, 991, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_202 :
    top_1bb_boxOk 4 ⟨991, 992, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_203 :
    top_1bb_boxOk 4 ⟨496, 497, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_204 :
    top_1bb_boxOk 4 ⟨497, 498, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_205 :
    top_1bb_boxOk 4 ⟨498, 499, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_206 :
    top_1bb_boxOk 4 ⟨499, 500, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_207 :
    top_1bb_boxOk 4 ⟨500, 501, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_208 :
    top_1bb_boxOk 4 ⟨501, 502, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_209 :
    top_1bb_boxOk 4 ⟨502, 503, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_210 :
    top_1bb_boxOk 4 ⟨503, 504, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_211 :
    top_1bb_boxOk 4 ⟨504, 505, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_212 :
    top_1bb_boxOk 4 ⟨505, 506, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_213 :
    top_1bb_boxOk 4 ⟨506, 507, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_214 :
    top_1bb_boxOk 4 ⟨507, 508, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_215 :
    top_1bb_boxOk 4 ⟨508, 509, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_216 :
    top_1bb_boxOk 4 ⟨509, 510, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_217 :
    top_1bb_boxOk 4 ⟨255, 256, 32, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_218 :
    top_1bb_boxOk 4 ⟨256, 257, 32, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_219 :
    top_1bb_boxOk 4 ⟨257, 258, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_220 :
    top_1bb_boxOk 4 ⟨258, 259, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_221 :
    top_1bb_boxOk 4 ⟨259, 260, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_222 :
    top_1bb_boxOk 4 ⟨260, 261, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_223 :
    top_1bb_boxOk 4 ⟨261, 262, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_224 :
    top_1bb_boxOk 4 ⟨262, 263, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_225 :
    top_1bb_boxOk 4 ⟨263, 264, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_226 :
    top_1bb_boxOk 4 ⟨264, 265, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_227 :
    top_1bb_boxOk 4 ⟨265, 266, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_228 :
    top_1bb_boxOk 4 ⟨266, 267, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_229 :
    top_1bb_boxOk 4 ⟨267, 268, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_230 :
    top_1bb_boxOk 4 ⟨268, 269, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_231 :
    top_1bb_boxOk 4 ⟨269, 270, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_232 :
    top_1bb_boxOk 4 ⟨270, 271, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_233 :
    top_1bb_boxOk 4 ⟨271, 273, 32, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_234 :
    top_1bb_boxOk 4 ⟨273, 275, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_235 :
    top_1bb_boxOk 4 ⟨275, 277, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_236 :
    top_1bb_boxOk 4 ⟨277, 279, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_237 :
    top_1bb_boxOk 4 ⟨279, 281, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_238 :
    top_1bb_boxOk 4 ⟨281, 283, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_239 :
    top_1bb_boxOk 4 ⟨283, 285, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_240 :
    top_1bb_boxOk 4 ⟨285, 287, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_241 :
    top_1bb_boxOk 4 ⟨287, 289, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_242 :
    top_1bb_boxOk 4 ⟨289, 291, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_243 :
    top_1bb_boxOk 4 ⟨291, 293, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_244 :
    top_1bb_boxOk 4 ⟨293, 295, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_245 :
    top_1bb_boxOk 4 ⟨295, 297, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_246 :
    top_1bb_boxOk 4 ⟨297, 299, 32, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_247 :
    top_1bb_boxOk 4 ⟨299, 301, 32, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_248 :
    top_1bb_boxOk 4 ⟨301, 303, 32, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_249 :
    top_1bb_boxOk 4 ⟨303, 305, 32, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_250 :
    top_1bb_boxOk 4 ⟨305, 309, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_251 :
    top_1bb_boxOk 4 ⟨309, 313, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_252 :
    top_1bb_boxOk 4 ⟨313, 317, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_253 :
    top_1bb_boxOk 4 ⟨317, 321, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_254 :
    top_1bb_boxOk 4 ⟨321, 325, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_255 :
    top_1bb_boxOk 4 ⟨325, 329, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_256 :
    top_1bb_boxOk 4 ⟨329, 333, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_257 :
    top_1bb_boxOk 4 ⟨333, 337, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_258 :
    top_1bb_boxOk 4 ⟨337, 341, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_259 :
    top_1bb_boxOk 4 ⟨341, 345, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_260 :
    top_1bb_boxOk 4 ⟨345, 349, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_261 :
    top_1bb_boxOk 4 ⟨349, 353, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_262 :
    top_1bb_boxOk 4 ⟨353, 357, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_263 :
    top_1bb_boxOk 4 ⟨357, 361, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_264 :
    top_1bb_boxOk 4 ⟨361, 365, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_265 :
    top_1bb_boxOk 4 ⟨365, 369, 32, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_266 :
    top_1bb_boxOk 4 ⟨369, 373, 32, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_267 :
    top_1bb_boxOk 4 ⟨373, 381, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_268 :
    top_1bb_boxOk 4 ⟨381, 389, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_269 :
    top_1bb_boxOk 4 ⟨389, 397, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_270 :
    top_1bb_boxOk 4 ⟨397, 405, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_271 :
    top_1bb_boxOk 4 ⟨405, 413, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_272 :
    top_1bb_boxOk 4 ⟨413, 421, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_273 :
    top_1bb_boxOk 4 ⟨421, 429, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_274 :
    top_1bb_boxOk 4 ⟨429, 437, 32, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_275 :
    top_1bb_boxOk 4 ⟨437, 445, 32, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_276 :
    top_1bb_boxOk 4 ⟨445, 453, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_277 :
    top_1bb_boxOk 4 ⟨453, 461, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_278 :
    top_1bb_boxOk 4 ⟨461, 469, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_279 :
    top_1bb_boxOk 4 ⟨469, 477, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_280 :
    top_1bb_boxOk 4 ⟨477, 485, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_281 :
    top_1bb_boxOk 4 ⟨485, 493, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_282 :
    top_1bb_boxOk 4 ⟨493, 509, 32, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_283 :
    top_1bb_boxOk 4 ⟨509, 525, 32, 23, 5, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_284 :
    top_1bb_boxOk 4 ⟨525, 541, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_285 :
    top_1bb_boxOk 4 ⟨541, 557, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_286 :
    top_1bb_boxOk 4 ⟨557, 573, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_287 :
    top_1bb_boxOk 4 ⟨573, 589, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_288 :
    top_1bb_boxOk 4 ⟨589, 605, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_289 :
    top_1bb_boxOk 4 ⟨605, 621, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_290 :
    top_1bb_boxOk 4 ⟨621, 637, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_291 :
    top_1bb_boxOk 4 ⟨637, 653, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_292 :
    top_1bb_boxOk 4 ⟨653, 669, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_293 :
    top_1bb_boxOk 4 ⟨669, 685, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_294 :
    top_1bb_boxOk 4 ⟨685, 701, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_295 :
    top_1bb_boxOk 4 ⟨701, 717, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_296 :
    top_1bb_boxOk 4 ⟨717, 749, 32, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_297 :
    top_1bb_boxOk 4 ⟨749, 781, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_298 :
    top_1bb_boxOk 4 ⟨781, 813, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_299 :
    top_1bb_boxOk 4 ⟨813, 845, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_300 :
    top_1bb_boxOk 4 ⟨845, 877, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_301 :
    top_1bb_boxOk 4 ⟨877, 909, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_302 :
    top_1bb_boxOk 4 ⟨909, 941, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_303 :
    top_1bb_boxOk 4 ⟨941, 973, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_304 :
    top_1bb_boxOk 4 ⟨973, 1005, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_305 :
    top_1bb_boxOk 4 ⟨1005, 1037, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_306 :
    top_1bb_boxOk 4 ⟨1037, 1069, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_307 :
    top_1bb_boxOk 4 ⟨1069, 1101, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_308 :
    top_1bb_boxOk 4 ⟨1101, 1133, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_309 :
    top_1bb_boxOk 4 ⟨1133, 1197, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_310 :
    top_1bb_boxOk 4 ⟨1197, 1261, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_311 :
    top_1bb_boxOk 4 ⟨1261, 1325, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_312 :
    top_1bb_boxOk 4 ⟨1325, 1389, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_313 :
    top_1bb_boxOk 4 ⟨1389, 1453, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_314 :
    top_1bb_boxOk 4 ⟨1453, 1517, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_315 :
    top_1bb_boxOk 4 ⟨1517, 1581, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_316 :
    top_1bb_boxOk 4 ⟨1581, 1645, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_317 :
    top_1bb_boxOk 4 ⟨1645, 1709, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_318 :
    top_1bb_boxOk 4 ⟨1709, 1773, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_319 :
    top_1bb_boxOk 4 ⟨1773, 1837, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_320 :
    top_1bb_boxOk 4 ⟨1837, 1920, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      4 60 1
      1355 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      4 60 1
      5 1 (top_1bb_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_59 <|
  hr
private theorem top_1bb_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      4 60 1
      401 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      4 60 1
      1355 256 (top_1bb_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_119 <|
  hr
private theorem top_1bb_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      4 60 1
      969 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      4 60 1
      401 64 (top_1bb_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_179 <|
  hr
private theorem top_1bb_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      4 60 1
      285 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      4 60 1
      969 128 (top_1bb_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_239 <|
  hr
private theorem top_1bb_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      4 60 1
      845 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      4 60 1
      285 32 (top_1bb_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_299 <|
  hr
private theorem top_1bb_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      4 60 1
      845 32 top_1bb_sp4_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp4_320 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_1bb_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      4 60 1
      5 1 top_1bb_sp4_boxes = true :=
  top_1bb_sp4_ok_s0 <|
  top_1bb_sp4_ok_s1 <|
  top_1bb_sp4_ok_s2 <|
  top_1bb_sp4_ok_s3 <|
  top_1bb_sp4_ok_s4 <|
  top_1bb_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
