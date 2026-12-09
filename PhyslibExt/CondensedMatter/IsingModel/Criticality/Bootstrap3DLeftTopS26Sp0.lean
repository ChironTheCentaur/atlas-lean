/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS26Core

/-!
# Single Spin Chunk 0 for `[0.505325, 0.505550] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS26` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS26_sp2_0 :
    ltS26_boxOk 2 ⟨384, 385, 128, 29, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_1 :
    ltS26_boxOk 2 ⟨385, 387, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_2 :
    ltS26_boxOk 2 ⟨387, 389, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_3 :
    ltS26_boxOk 2 ⟨389, 393, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_4 :
    ltS26_boxOk 2 ⟨393, 397, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_5 :
    ltS26_boxOk 2 ⟨397, 401, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_6 :
    ltS26_boxOk 2 ⟨401, 405, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_7 :
    ltS26_boxOk 2 ⟨405, 409, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_8 :
    ltS26_boxOk 2 ⟨409, 413, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_9 :
    ltS26_boxOk 2 ⟨413, 417, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_10 :
    ltS26_boxOk 2 ⟨417, 421, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_11 :
    ltS26_boxOk 2 ⟨421, 425, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_12 :
    ltS26_boxOk 2 ⟨425, 429, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_13 :
    ltS26_boxOk 2 ⟨429, 437, 128, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_14 :
    ltS26_boxOk 2 ⟨437, 445, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_15 :
    ltS26_boxOk 2 ⟨445, 453, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_16 :
    ltS26_boxOk 2 ⟨453, 461, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_17 :
    ltS26_boxOk 2 ⟨461, 469, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_18 :
    ltS26_boxOk 2 ⟨469, 477, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_19 :
    ltS26_boxOk 2 ⟨477, 485, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_20 :
    ltS26_boxOk 2 ⟨485, 493, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_21 :
    ltS26_boxOk 2 ⟨493, 501, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_22 :
    ltS26_boxOk 2 ⟨501, 509, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_23 :
    ltS26_boxOk 2 ⟨509, 517, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_24 :
    ltS26_boxOk 2 ⟨517, 525, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_25 :
    ltS26_boxOk 2 ⟨525, 533, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_26 :
    ltS26_boxOk 2 ⟨533, 541, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_27 :
    ltS26_boxOk 2 ⟨541, 549, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_28 :
    ltS26_boxOk 2 ⟨549, 557, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_29 :
    ltS26_boxOk 2 ⟨557, 565, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_30 :
    ltS26_boxOk 2 ⟨565, 573, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_31 :
    ltS26_boxOk 2 ⟨573, 577, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_32 :
    ltS26_boxOk 2 ⟨577, 581, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_33 :
    ltS26_boxOk 2 ⟨581, 585, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_34 :
    ltS26_boxOk 2 ⟨585, 589, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_35 :
    ltS26_boxOk 2 ⟨589, 593, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_36 :
    ltS26_boxOk 2 ⟨593, 597, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_37 :
    ltS26_boxOk 2 ⟨597, 601, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_38 :
    ltS26_boxOk 2 ⟨601, 605, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_39 :
    ltS26_boxOk 2 ⟨605, 609, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_40 :
    ltS26_boxOk 2 ⟨609, 613, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_41 :
    ltS26_boxOk 2 ⟨613, 617, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_42 :
    ltS26_boxOk 2 ⟨617, 621, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_43 :
    ltS26_boxOk 2 ⟨621, 625, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_44 :
    ltS26_boxOk 2 ⟨625, 629, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_45 :
    ltS26_boxOk 2 ⟨629, 633, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_46 :
    ltS26_boxOk 2 ⟨633, 637, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_47 :
    ltS26_boxOk 2 ⟨637, 641, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_48 :
    ltS26_boxOk 2 ⟨641, 645, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_49 :
    ltS26_boxOk 2 ⟨645, 649, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_50 :
    ltS26_boxOk 2 ⟨649, 653, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_51 :
    ltS26_boxOk 2 ⟨653, 657, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_52 :
    ltS26_boxOk 2 ⟨657, 661, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_53 :
    ltS26_boxOk 2 ⟨661, 665, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_54 :
    ltS26_boxOk 2 ⟨665, 669, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_55 :
    ltS26_boxOk 2 ⟨669, 673, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_56 :
    ltS26_boxOk 2 ⟨673, 677, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_57 :
    ltS26_boxOk 2 ⟨677, 681, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_58 :
    ltS26_boxOk 2 ⟨681, 683, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_59 :
    ltS26_boxOk 2 ⟨683, 685, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_60 :
    ltS26_boxOk 2 ⟨685, 687, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_61 :
    ltS26_boxOk 2 ⟨687, 689, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_62 :
    ltS26_boxOk 2 ⟨689, 691, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_63 :
    ltS26_boxOk 2 ⟨691, 693, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_64 :
    ltS26_boxOk 2 ⟨693, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_65 :
    ltS26_boxOk 2 ⟨695, 697, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_66 :
    ltS26_boxOk 2 ⟨697, 699, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_67 :
    ltS26_boxOk 2 ⟨699, 701, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_68 :
    ltS26_boxOk 2 ⟨701, 703, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_69 :
    ltS26_boxOk 2 ⟨703, 705, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_70 :
    ltS26_boxOk 2 ⟨705, 707, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_71 :
    ltS26_boxOk 2 ⟨707, 709, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_72 :
    ltS26_boxOk 2 ⟨709, 711, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_73 :
    ltS26_boxOk 2 ⟨711, 713, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_74 :
    ltS26_boxOk 2 ⟨713, 715, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_75 :
    ltS26_boxOk 2 ⟨715, 716, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_76 :
    ltS26_boxOk 2 ⟨716, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_77 :
    ltS26_boxOk 2 ⟨717, 718, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_78 :
    ltS26_boxOk 2 ⟨718, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_79 :
    ltS26_boxOk 2 ⟨719, 720, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_80 :
    ltS26_boxOk 2 ⟨720, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_81 :
    ltS26_boxOk 2 ⟨721, 722, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_82 :
    ltS26_boxOk 2 ⟨722, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_83 :
    ltS26_boxOk 2 ⟨723, 724, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_84 :
    ltS26_boxOk 2 ⟨724, 725, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_85 :
    ltS26_boxOk 2 ⟨725, 726, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_86 :
    ltS26_boxOk 2 ⟨726, 727, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_87 :
    ltS26_boxOk 2 ⟨727, 728, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_88 :
    ltS26_boxOk 2 ⟨728, 729, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_89 :
    ltS26_boxOk 2 ⟨729, 730, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_90 :
    ltS26_boxOk 2 ⟨730, 731, 128, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_91 :
    ltS26_boxOk 2 ⟨1462, 1463, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_92 :
    ltS26_boxOk 2 ⟨1463, 1464, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_93 :
    ltS26_boxOk 2 ⟨1464, 1465, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_94 :
    ltS26_boxOk 2 ⟨1465, 1466, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_95 :
    ltS26_boxOk 2 ⟨1466, 1467, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_96 :
    ltS26_boxOk 2 ⟨1467, 1468, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_97 :
    ltS26_boxOk 2 ⟨1468, 1469, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_98 :
    ltS26_boxOk 2 ⟨1469, 1470, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_99 :
    ltS26_boxOk 2 ⟨1470, 1471, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_100 :
    ltS26_boxOk 2 ⟨1471, 1473, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_101 :
    ltS26_boxOk 2 ⟨1473, 1475, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_102 :
    ltS26_boxOk 2 ⟨1475, 1477, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_103 :
    ltS26_boxOk 2 ⟨1477, 1479, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_104 :
    ltS26_boxOk 2 ⟨1479, 1481, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_105 :
    ltS26_boxOk 2 ⟨1481, 1483, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_106 :
    ltS26_boxOk 2 ⟨1483, 1485, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_107 :
    ltS26_boxOk 2 ⟨1485, 1487, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_108 :
    ltS26_boxOk 2 ⟨1487, 1489, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_109 :
    ltS26_boxOk 2 ⟨1489, 1491, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_110 :
    ltS26_boxOk 2 ⟨1491, 1493, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_111 :
    ltS26_boxOk 2 ⟨1493, 1495, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_112 :
    ltS26_boxOk 2 ⟨1495, 1497, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_113 :
    ltS26_boxOk 2 ⟨1497, 1499, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_114 :
    ltS26_boxOk 2 ⟨1499, 1501, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_115 :
    ltS26_boxOk 2 ⟨1501, 1503, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_116 :
    ltS26_boxOk 2 ⟨1503, 1507, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_117 :
    ltS26_boxOk 2 ⟨1507, 1511, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_118 :
    ltS26_boxOk 2 ⟨1511, 1515, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_119 :
    ltS26_boxOk 2 ⟨1515, 1519, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_120 :
    ltS26_boxOk 2 ⟨1519, 1523, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_121 :
    ltS26_boxOk 2 ⟨1523, 1527, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_122 :
    ltS26_boxOk 2 ⟨1527, 1531, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_123 :
    ltS26_boxOk 2 ⟨1531, 1535, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_124 :
    ltS26_boxOk 2 ⟨1535, 1539, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_125 :
    ltS26_boxOk 2 ⟨1539, 1543, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_126 :
    ltS26_boxOk 2 ⟨1543, 1547, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_127 :
    ltS26_boxOk 2 ⟨1547, 1551, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_128 :
    ltS26_boxOk 2 ⟨1551, 1555, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_129 :
    ltS26_boxOk 2 ⟨1555, 1559, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_130 :
    ltS26_boxOk 2 ⟨1559, 1563, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_131 :
    ltS26_boxOk 2 ⟨1563, 1567, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_132 :
    ltS26_boxOk 2 ⟨1567, 1571, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_133 :
    ltS26_boxOk 2 ⟨1571, 1575, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_134 :
    ltS26_boxOk 2 ⟨1575, 1579, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_135 :
    ltS26_boxOk 2 ⟨1579, 1583, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_136 :
    ltS26_boxOk 2 ⟨1583, 1591, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_137 :
    ltS26_boxOk 2 ⟨1591, 1599, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_138 :
    ltS26_boxOk 2 ⟨1599, 1607, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_139 :
    ltS26_boxOk 2 ⟨1607, 1615, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_140 :
    ltS26_boxOk 2 ⟨1615, 1623, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_141 :
    ltS26_boxOk 2 ⟨1623, 1631, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_142 :
    ltS26_boxOk 2 ⟨1631, 1639, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_143 :
    ltS26_boxOk 2 ⟨1639, 1647, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_144 :
    ltS26_boxOk 2 ⟨1647, 1655, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_145 :
    ltS26_boxOk 2 ⟨1655, 1663, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_146 :
    ltS26_boxOk 2 ⟨1663, 1671, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_147 :
    ltS26_boxOk 2 ⟨1671, 1679, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_148 :
    ltS26_boxOk 2 ⟨1679, 1687, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_149 :
    ltS26_boxOk 2 ⟨1687, 1695, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_150 :
    ltS26_boxOk 2 ⟨1695, 1703, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_151 :
    ltS26_boxOk 2 ⟨1703, 1711, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_152 :
    ltS26_boxOk 2 ⟨1711, 1719, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_153 :
    ltS26_boxOk 2 ⟨1719, 1727, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_154 :
    ltS26_boxOk 2 ⟨1727, 1735, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_155 :
    ltS26_boxOk 2 ⟨1735, 1743, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_156 :
    ltS26_boxOk 2 ⟨1743, 1751, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_157 :
    ltS26_boxOk 2 ⟨1751, 1759, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_158 :
    ltS26_boxOk 2 ⟨1759, 1767, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_159 :
    ltS26_boxOk 2 ⟨1767, 1775, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_160 :
    ltS26_boxOk 2 ⟨1775, 1783, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_161 :
    ltS26_boxOk 2 ⟨1783, 1791, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_162 :
    ltS26_boxOk 2 ⟨1791, 1799, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_163 :
    ltS26_boxOk 2 ⟨1799, 1807, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_164 :
    ltS26_boxOk 2 ⟨1807, 1815, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_165 :
    ltS26_boxOk 2 ⟨1815, 1823, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_166 :
    ltS26_boxOk 2 ⟨1823, 1831, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_167 :
    ltS26_boxOk 2 ⟨1831, 1839, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_168 :
    ltS26_boxOk 2 ⟨1839, 1847, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_169 :
    ltS26_boxOk 2 ⟨1847, 1855, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_170 :
    ltS26_boxOk 2 ⟨1855, 1863, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_171 :
    ltS26_boxOk 2 ⟨1863, 1871, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_172 :
    ltS26_boxOk 2 ⟨1871, 1879, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_173 :
    ltS26_boxOk 2 ⟨1879, 1887, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_174 :
    ltS26_boxOk 2 ⟨1887, 1903, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_175 :
    ltS26_boxOk 2 ⟨1903, 1919, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_176 :
    ltS26_boxOk 2 ⟨1919, 1935, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_177 :
    ltS26_boxOk 2 ⟨1935, 1951, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_178 :
    ltS26_boxOk 2 ⟨1951, 1967, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_179 :
    ltS26_boxOk 2 ⟨1967, 1983, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_180 :
    ltS26_boxOk 2 ⟨1983, 1999, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_181 :
    ltS26_boxOk 2 ⟨1999, 2015, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_182 :
    ltS26_boxOk 2 ⟨2015, 2031, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_183 :
    ltS26_boxOk 2 ⟨2031, 2047, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_184 :
    ltS26_boxOk 2 ⟨2047, 2063, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_185 :
    ltS26_boxOk 2 ⟨2063, 2079, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_186 :
    ltS26_boxOk 2 ⟨2079, 2095, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_187 :
    ltS26_boxOk 2 ⟨2095, 2111, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_188 :
    ltS26_boxOk 2 ⟨2111, 2127, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_189 :
    ltS26_boxOk 2 ⟨2127, 2143, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_190 :
    ltS26_boxOk 2 ⟨2143, 2159, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_191 :
    ltS26_boxOk 2 ⟨2159, 2175, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_192 :
    ltS26_boxOk 2 ⟨2175, 2191, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_193 :
    ltS26_boxOk 2 ⟨2191, 2207, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_194 :
    ltS26_boxOk 2 ⟨2207, 2223, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_195 :
    ltS26_boxOk 2 ⟨2223, 2239, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_196 :
    ltS26_boxOk 2 ⟨2239, 2255, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_197 :
    ltS26_boxOk 2 ⟨2255, 2271, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_198 :
    ltS26_boxOk 2 ⟨2271, 2287, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_199 :
    ltS26_boxOk 2 ⟨2287, 2303, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_200 :
    ltS26_boxOk 2 ⟨2303, 2319, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_201 :
    ltS26_boxOk 2 ⟨2319, 2335, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_202 :
    ltS26_boxOk 2 ⟨2335, 2351, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_203 :
    ltS26_boxOk 2 ⟨2351, 2367, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_204 :
    ltS26_boxOk 2 ⟨2367, 2383, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_205 :
    ltS26_boxOk 2 ⟨2383, 2391, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_206 :
    ltS26_boxOk 2 ⟨2391, 2399, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_207 :
    ltS26_boxOk 2 ⟨2399, 2407, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_208 :
    ltS26_boxOk 2 ⟨2407, 2415, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_209 :
    ltS26_boxOk 2 ⟨2415, 2423, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_210 :
    ltS26_boxOk 2 ⟨2423, 2431, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_211 :
    ltS26_boxOk 2 ⟨2431, 2439, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_212 :
    ltS26_boxOk 2 ⟨2439, 2447, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_213 :
    ltS26_boxOk 2 ⟨2447, 2455, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_214 :
    ltS26_boxOk 2 ⟨2455, 2463, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_215 :
    ltS26_boxOk 2 ⟨2463, 2471, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_216 :
    ltS26_boxOk 2 ⟨2471, 2479, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_217 :
    ltS26_boxOk 2 ⟨2479, 2487, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_218 :
    ltS26_boxOk 2 ⟨2487, 2495, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_219 :
    ltS26_boxOk 2 ⟨2495, 2503, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_220 :
    ltS26_boxOk 2 ⟨2503, 2511, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_221 :
    ltS26_boxOk 2 ⟨2511, 2519, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_222 :
    ltS26_boxOk 2 ⟨2519, 2527, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_223 :
    ltS26_boxOk 2 ⟨2527, 2535, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_224 :
    ltS26_boxOk 2 ⟨2535, 2543, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_225 :
    ltS26_boxOk 2 ⟨2543, 2551, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_226 :
    ltS26_boxOk 2 ⟨2551, 2559, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_227 :
    ltS26_boxOk 2 ⟨2559, 2567, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_228 :
    ltS26_boxOk 2 ⟨2567, 2575, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_229 :
    ltS26_boxOk 2 ⟨2575, 2583, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_230 :
    ltS26_boxOk 2 ⟨2583, 2591, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_231 :
    ltS26_boxOk 2 ⟨2591, 2599, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_232 :
    ltS26_boxOk 2 ⟨2599, 2607, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_233 :
    ltS26_boxOk 2 ⟨2607, 2615, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_234 :
    ltS26_boxOk 2 ⟨2615, 2623, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_235 :
    ltS26_boxOk 2 ⟨2623, 2631, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_236 :
    ltS26_boxOk 2 ⟨2631, 2639, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_237 :
    ltS26_boxOk 2 ⟨2639, 2647, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_238 :
    ltS26_boxOk 2 ⟨2647, 2655, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_239 :
    ltS26_boxOk 2 ⟨2655, 2663, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_240 :
    ltS26_boxOk 2 ⟨2663, 2671, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_241 :
    ltS26_boxOk 2 ⟨2671, 2679, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_242 :
    ltS26_boxOk 2 ⟨2679, 2687, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_243 :
    ltS26_boxOk 2 ⟨2687, 2695, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_244 :
    ltS26_boxOk 2 ⟨2695, 2703, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_245 :
    ltS26_boxOk 2 ⟨2703, 2711, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_246 :
    ltS26_boxOk 2 ⟨2711, 2719, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_247 :
    ltS26_boxOk 2 ⟨2719, 2727, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_248 :
    ltS26_boxOk 2 ⟨2727, 2735, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_249 :
    ltS26_boxOk 2 ⟨2735, 2743, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_250 :
    ltS26_boxOk 2 ⟨2743, 2751, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_251 :
    ltS26_boxOk 2 ⟨2751, 2759, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_252 :
    ltS26_boxOk 2 ⟨2759, 2767, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_253 :
    ltS26_boxOk 2 ⟨2767, 2775, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_254 :
    ltS26_boxOk 2 ⟨2775, 2783, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_255 :
    ltS26_boxOk 2 ⟨2783, 2791, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_256 :
    ltS26_boxOk 2 ⟨2791, 2799, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_257 :
    ltS26_boxOk 2 ⟨2799, 2807, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_258 :
    ltS26_boxOk 2 ⟨2807, 2815, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_259 :
    ltS26_boxOk 2 ⟨2815, 2823, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_260 :
    ltS26_boxOk 2 ⟨2823, 2831, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_261 :
    ltS26_boxOk 2 ⟨2831, 2839, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_262 :
    ltS26_boxOk 2 ⟨2839, 2847, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_263 :
    ltS26_boxOk 2 ⟨2847, 2855, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_264 :
    ltS26_boxOk 2 ⟨2855, 2863, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_265 :
    ltS26_boxOk 2 ⟨2863, 2871, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_266 :
    ltS26_boxOk 2 ⟨2871, 2879, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_267 :
    ltS26_boxOk 2 ⟨2879, 2887, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_268 :
    ltS26_boxOk 2 ⟨2887, 2895, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_269 :
    ltS26_boxOk 2 ⟨2895, 2903, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_270 :
    ltS26_boxOk 2 ⟨2903, 2911, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_271 :
    ltS26_boxOk 2 ⟨2911, 2919, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_272 :
    ltS26_boxOk 2 ⟨2919, 2927, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_273 :
    ltS26_boxOk 2 ⟨2927, 2935, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_274 :
    ltS26_boxOk 2 ⟨2935, 2943, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_275 :
    ltS26_boxOk 2 ⟨2943, 2951, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_276 :
    ltS26_boxOk 2 ⟨2951, 2959, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_277 :
    ltS26_boxOk 2 ⟨2959, 2975, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_278 :
    ltS26_boxOk 2 ⟨2975, 2991, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_279 :
    ltS26_boxOk 2 ⟨2991, 3007, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_280 :
    ltS26_boxOk 2 ⟨3007, 3023, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_281 :
    ltS26_boxOk 2 ⟨3023, 3039, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_282 :
    ltS26_boxOk 2 ⟨3039, 3055, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_283 :
    ltS26_boxOk 2 ⟨3055, 3071, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_284 :
    ltS26_boxOk 2 ⟨3071, 3087, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_285 :
    ltS26_boxOk 2 ⟨3087, 3103, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_286 :
    ltS26_boxOk 2 ⟨3103, 3119, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_287 :
    ltS26_boxOk 2 ⟨3119, 3135, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_288 :
    ltS26_boxOk 2 ⟨3135, 3151, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_289 :
    ltS26_boxOk 2 ⟨3151, 3167, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_290 :
    ltS26_boxOk 2 ⟨3167, 3183, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_291 :
    ltS26_boxOk 2 ⟨3183, 3199, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_292 :
    ltS26_boxOk 2 ⟨3199, 3215, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_293 :
    ltS26_boxOk 2 ⟨3215, 3231, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_294 :
    ltS26_boxOk 2 ⟨3231, 3247, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_295 :
    ltS26_boxOk 2 ⟨3247, 3263, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_296 :
    ltS26_boxOk 2 ⟨3263, 3279, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_297 :
    ltS26_boxOk 2 ⟨3279, 3295, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_298 :
    ltS26_boxOk 2 ⟨3295, 3311, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_299 :
    ltS26_boxOk 2 ⟨3311, 3327, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_300 :
    ltS26_boxOk 2 ⟨3327, 3343, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_301 :
    ltS26_boxOk 2 ⟨3343, 3375, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_302 :
    ltS26_boxOk 2 ⟨3375, 3407, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_303 :
    ltS26_boxOk 2 ⟨3407, 3439, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_304 :
    ltS26_boxOk 2 ⟨3439, 3471, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_305 :
    ltS26_boxOk 2 ⟨3471, 3503, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_306 :
    ltS26_boxOk 2 ⟨3503, 3535, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_307 :
    ltS26_boxOk 2 ⟨3535, 3567, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_308 :
    ltS26_boxOk 2 ⟨3567, 3599, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_309 :
    ltS26_boxOk 2 ⟨3599, 3631, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_310 :
    ltS26_boxOk 2 ⟨3631, 3663, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_311 :
    ltS26_boxOk 2 ⟨3663, 3695, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_312 :
    ltS26_boxOk 2 ⟨3695, 3727, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_313 :
    ltS26_boxOk 2 ⟨3727, 3759, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_314 :
    ltS26_boxOk 2 ⟨3759, 3791, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_315 :
    ltS26_boxOk 2 ⟨3791, 3823, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_316 :
    ltS26_boxOk 2 ⟨3823, 3855, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_317 :
    ltS26_boxOk 2 ⟨3855, 3887, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_318 :
    ltS26_boxOk 2 ⟨3887, 3919, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_319 :
    ltS26_boxOk 2 ⟨3919, 3951, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_320 :
    ltS26_boxOk 2 ⟨3951, 3983, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_321 :
    ltS26_boxOk 2 ⟨3983, 4015, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_322 :
    ltS26_boxOk 2 ⟨4015, 4047, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_323 :
    ltS26_boxOk 2 ⟨4047, 4079, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_324 :
    ltS26_boxOk 2 ⟨4079, 4143, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_325 :
    ltS26_boxOk 2 ⟨4143, 4207, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_326 :
    ltS26_boxOk 2 ⟨4207, 4271, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_327 :
    ltS26_boxOk 2 ⟨4271, 4335, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_328 :
    ltS26_boxOk 2 ⟨4335, 4399, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_329 :
    ltS26_boxOk 2 ⟨4399, 4463, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_330 :
    ltS26_boxOk 2 ⟨4463, 4527, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_331 :
    ltS26_boxOk 2 ⟨4527, 4591, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_332 :
    ltS26_boxOk 2 ⟨4591, 4655, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_333 :
    ltS26_boxOk 2 ⟨4655, 4719, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_334 :
    ltS26_boxOk 2 ⟨4719, 4783, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_335 :
    ltS26_boxOk 2 ⟨4783, 4847, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_336 :
    ltS26_boxOk 2 ⟨4847, 4911, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_337 :
    ltS26_boxOk 2 ⟨4911, 4975, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_338 :
    ltS26_boxOk 2 ⟨4975, 5039, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_339 :
    ltS26_boxOk 2 ⟨5039, 5103, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_340 :
    ltS26_boxOk 2 ⟨5103, 5167, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_341 :
    ltS26_boxOk 2 ⟨5167, 5231, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_342 :
    ltS26_boxOk 2 ⟨5231, 5295, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_343 :
    ltS26_boxOk 2 ⟨5295, 5359, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_344 :
    ltS26_boxOk 2 ⟨5359, 5423, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_345 :
    ltS26_boxOk 2 ⟨5423, 5487, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_346 :
    ltS26_boxOk 2 ⟨5487, 5551, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_347 :
    ltS26_boxOk 2 ⟨5551, 5679, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_348 :
    ltS26_boxOk 2 ⟨5679, 5807, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_349 :
    ltS26_boxOk 2 ⟨5807, 5935, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_350 :
    ltS26_boxOk 2 ⟨5935, 6063, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_351 :
    ltS26_boxOk 2 ⟨6063, 6191, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_352 :
    ltS26_boxOk 2 ⟨6191, 6319, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_353 :
    ltS26_boxOk 2 ⟨6319, 6447, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_354 :
    ltS26_boxOk 2 ⟨6447, 6575, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_355 :
    ltS26_boxOk 2 ⟨6575, 6703, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_356 :
    ltS26_boxOk 2 ⟨6703, 6831, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_357 :
    ltS26_boxOk 2 ⟨6831, 6959, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_358 :
    ltS26_boxOk 2 ⟨6959, 7087, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_359 :
    ltS26_boxOk 2 ⟨7087, 7215, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_360 :
    ltS26_boxOk 2 ⟨7215, 7343, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_361 :
    ltS26_boxOk 2 ⟨7343, 7471, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_362 :
    ltS26_boxOk 2 ⟨7471, 7599, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_363 :
    ltS26_boxOk 2 ⟨7599, 7727, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_364 :
    ltS26_boxOk 2 ⟨7727, 7855, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_365 :
    ltS26_boxOk 2 ⟨7855, 7983, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_366 :
    ltS26_boxOk 2 ⟨7983, 8111, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_367 :
    ltS26_boxOk 2 ⟨8111, 8239, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_368 :
    ltS26_boxOk 2 ⟨8239, 8495, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_369 :
    ltS26_boxOk 2 ⟨8495, 8751, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_370 :
    ltS26_boxOk 2 ⟨8751, 9007, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_371 :
    ltS26_boxOk 2 ⟨9007, 9263, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_372 :
    ltS26_boxOk 2 ⟨9263, 9519, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_373 :
    ltS26_boxOk 2 ⟨9519, 9775, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_374 :
    ltS26_boxOk 2 ⟨9775, 10031, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_375 :
    ltS26_boxOk 2 ⟨10031, 10287, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_376 :
    ltS26_boxOk 2 ⟨10287, 10543, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_377 :
    ltS26_boxOk 2 ⟨10543, 10799, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_378 :
    ltS26_boxOk 2 ⟨10799, 11055, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_379 :
    ltS26_boxOk 2 ⟨11055, 11311, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_380 :
    ltS26_boxOk 2 ⟨11311, 11567, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_381 :
    ltS26_boxOk 2 ⟨11567, 11823, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_382 :
    ltS26_boxOk 2 ⟨11823, 12079, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_383 :
    ltS26_boxOk 2 ⟨12079, 12335, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_384 :
    ltS26_boxOk 2 ⟨12335, 12591, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_385 :
    ltS26_boxOk 2 ⟨12591, 12847, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_386 :
    ltS26_boxOk 2 ⟨12847, 13103, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_387 :
    ltS26_boxOk 2 ⟨13103, 13359, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_388 :
    ltS26_boxOk 2 ⟨13359, 13615, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_389 :
    ltS26_boxOk 2 ⟨13615, 14127, 256, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_390 :
    ltS26_boxOk 2 ⟨14127, 14639, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_391 :
    ltS26_boxOk 2 ⟨29278, 29999, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_392 :
    ltS26_boxOk 2 ⟨29999, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      685 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      3 1 (ltS26_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_59 <|
  hr
private theorem ltS26_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      1519 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      685 128 (ltS26_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_119 <|
  hr
private theorem ltS26_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      1983 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      1519 256 (ltS26_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_179 <|
  hr
private theorem ltS26_sp2_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      2663 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      1983 256 (ltS26_sp2_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_239 <|
  hr
private theorem ltS26_sp2_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      3327 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      2663 256 (ltS26_sp2_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_299 <|
  hr
private theorem ltS26_sp2_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      7215 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      3327 256 (ltS26_sp2_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_359 <|
  hr
private theorem ltS26_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      7215 256 ltS26_sp2_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp2_392 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS26_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      2 60 1
      3 1 ltS26_sp2_boxes = true :=
  ltS26_sp2_ok_s0 <|
  ltS26_sp2_ok_s1 <|
  ltS26_sp2_ok_s2 <|
  ltS26_sp2_ok_s3 <|
  ltS26_sp2_ok_s4 <|
  ltS26_sp2_ok_s5 <|
  ltS26_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
