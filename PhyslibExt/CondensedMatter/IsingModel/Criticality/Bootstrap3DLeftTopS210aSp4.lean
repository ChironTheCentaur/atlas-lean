/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210aCore

/-!
# Single Spin Chunk 4 for `[0.505940, 0.505980] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS210a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210a_sp10_0 :
    ltS210a_boxOk 10 ⟨5632, 5633, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_1 :
    ltS210a_boxOk 10 ⟨5633, 5634, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_2 :
    ltS210a_boxOk 10 ⟨5634, 5635, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_3 :
    ltS210a_boxOk 10 ⟨5635, 5636, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_4 :
    ltS210a_boxOk 10 ⟨5636, 5637, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_5 :
    ltS210a_boxOk 10 ⟨5637, 5638, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_6 :
    ltS210a_boxOk 10 ⟨5638, 5639, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_7 :
    ltS210a_boxOk 10 ⟨5639, 5640, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_8 :
    ltS210a_boxOk 10 ⟨5640, 5641, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_9 :
    ltS210a_boxOk 10 ⟨11282, 11283, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_10 :
    ltS210a_boxOk 10 ⟨11283, 11284, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_11 :
    ltS210a_boxOk 10 ⟨11284, 11285, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_12 :
    ltS210a_boxOk 10 ⟨11285, 11286, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_13 :
    ltS210a_boxOk 10 ⟨11286, 11287, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_14 :
    ltS210a_boxOk 10 ⟨11287, 11288, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_15 :
    ltS210a_boxOk 10 ⟨11288, 11289, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_16 :
    ltS210a_boxOk 10 ⟨11289, 11290, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_17 :
    ltS210a_boxOk 10 ⟨11290, 11291, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_18 :
    ltS210a_boxOk 10 ⟨11291, 11292, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_19 :
    ltS210a_boxOk 10 ⟨11292, 11293, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_20 :
    ltS210a_boxOk 10 ⟨11293, 11294, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_21 :
    ltS210a_boxOk 10 ⟨11294, 11295, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_22 :
    ltS210a_boxOk 10 ⟨11295, 11296, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_23 :
    ltS210a_boxOk 10 ⟨11296, 11297, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_24 :
    ltS210a_boxOk 10 ⟨11297, 11298, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_25 :
    ltS210a_boxOk 10 ⟨11298, 11299, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_26 :
    ltS210a_boxOk 10 ⟨11299, 11300, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_27 :
    ltS210a_boxOk 10 ⟨11300, 11301, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_28 :
    ltS210a_boxOk 10 ⟨11301, 11302, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_29 :
    ltS210a_boxOk 10 ⟨11302, 11303, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_30 :
    ltS210a_boxOk 10 ⟨11303, 11304, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_31 :
    ltS210a_boxOk 10 ⟨11304, 11305, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_32 :
    ltS210a_boxOk 10 ⟨11305, 11307, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_33 :
    ltS210a_boxOk 10 ⟨11307, 11309, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_34 :
    ltS210a_boxOk 10 ⟨11309, 11311, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_35 :
    ltS210a_boxOk 10 ⟨11311, 11313, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_36 :
    ltS210a_boxOk 10 ⟨11313, 11315, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_37 :
    ltS210a_boxOk 10 ⟨11315, 11317, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_38 :
    ltS210a_boxOk 10 ⟨11317, 11319, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_39 :
    ltS210a_boxOk 10 ⟨11319, 11321, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_40 :
    ltS210a_boxOk 10 ⟨11321, 11323, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_41 :
    ltS210a_boxOk 10 ⟨11323, 11325, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_42 :
    ltS210a_boxOk 10 ⟨11325, 11327, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_43 :
    ltS210a_boxOk 10 ⟨11327, 11329, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_44 :
    ltS210a_boxOk 10 ⟨11329, 11333, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_45 :
    ltS210a_boxOk 10 ⟨11333, 11337, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_46 :
    ltS210a_boxOk 10 ⟨11337, 11341, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_47 :
    ltS210a_boxOk 10 ⟨11341, 11345, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_48 :
    ltS210a_boxOk 10 ⟨11345, 11349, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_49 :
    ltS210a_boxOk 10 ⟨11349, 11353, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_50 :
    ltS210a_boxOk 10 ⟨11353, 11357, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_51 :
    ltS210a_boxOk 10 ⟨11357, 11361, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_52 :
    ltS210a_boxOk 10 ⟨11361, 11365, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_53 :
    ltS210a_boxOk 10 ⟨11365, 11369, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_54 :
    ltS210a_boxOk 10 ⟨11369, 11373, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_55 :
    ltS210a_boxOk 10 ⟨11373, 11377, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_56 :
    ltS210a_boxOk 10 ⟨11377, 11381, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_57 :
    ltS210a_boxOk 10 ⟨11381, 11385, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_58 :
    ltS210a_boxOk 10 ⟨11385, 11389, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_59 :
    ltS210a_boxOk 10 ⟨11389, 11393, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_60 :
    ltS210a_boxOk 10 ⟨11393, 11397, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_61 :
    ltS210a_boxOk 10 ⟨11397, 11405, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_62 :
    ltS210a_boxOk 10 ⟨11405, 11413, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_63 :
    ltS210a_boxOk 10 ⟨11413, 11421, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_64 :
    ltS210a_boxOk 10 ⟨11421, 11429, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_65 :
    ltS210a_boxOk 10 ⟨11429, 11437, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_66 :
    ltS210a_boxOk 10 ⟨11437, 11445, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_67 :
    ltS210a_boxOk 10 ⟨11445, 11453, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_68 :
    ltS210a_boxOk 10 ⟨11453, 11461, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_69 :
    ltS210a_boxOk 10 ⟨11461, 11469, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_70 :
    ltS210a_boxOk 10 ⟨11469, 11477, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_71 :
    ltS210a_boxOk 10 ⟨11477, 11485, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_72 :
    ltS210a_boxOk 10 ⟨11485, 11493, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_73 :
    ltS210a_boxOk 10 ⟨11493, 11501, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_74 :
    ltS210a_boxOk 10 ⟨11501, 11509, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_75 :
    ltS210a_boxOk 10 ⟨11509, 11517, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_76 :
    ltS210a_boxOk 10 ⟨11517, 11525, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_77 :
    ltS210a_boxOk 10 ⟨11525, 11533, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_78 :
    ltS210a_boxOk 10 ⟨11533, 11541, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_79 :
    ltS210a_boxOk 10 ⟨11541, 11549, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_80 :
    ltS210a_boxOk 10 ⟨11549, 11557, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_81 :
    ltS210a_boxOk 10 ⟨11557, 11565, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_82 :
    ltS210a_boxOk 10 ⟨11565, 11573, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_83 :
    ltS210a_boxOk 10 ⟨11573, 11581, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_84 :
    ltS210a_boxOk 10 ⟨11581, 11589, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_85 :
    ltS210a_boxOk 10 ⟨11589, 11597, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_86 :
    ltS210a_boxOk 10 ⟨11597, 11605, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_87 :
    ltS210a_boxOk 10 ⟨11605, 11613, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_88 :
    ltS210a_boxOk 10 ⟨11613, 11621, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_89 :
    ltS210a_boxOk 10 ⟨11621, 11629, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_90 :
    ltS210a_boxOk 10 ⟨11629, 11637, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_91 :
    ltS210a_boxOk 10 ⟨11637, 11645, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_92 :
    ltS210a_boxOk 10 ⟨11645, 11653, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_93 :
    ltS210a_boxOk 10 ⟨11653, 11669, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_94 :
    ltS210a_boxOk 10 ⟨11669, 11685, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_95 :
    ltS210a_boxOk 10 ⟨11685, 11701, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_96 :
    ltS210a_boxOk 10 ⟨11701, 11717, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_97 :
    ltS210a_boxOk 10 ⟨11717, 11733, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_98 :
    ltS210a_boxOk 10 ⟨11733, 11749, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_99 :
    ltS210a_boxOk 10 ⟨11749, 11765, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_100 :
    ltS210a_boxOk 10 ⟨11765, 11781, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_101 :
    ltS210a_boxOk 10 ⟨11781, 11797, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_102 :
    ltS210a_boxOk 10 ⟨11797, 11813, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_103 :
    ltS210a_boxOk 10 ⟨11813, 11829, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_104 :
    ltS210a_boxOk 10 ⟨11829, 11845, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_105 :
    ltS210a_boxOk 10 ⟨11845, 11861, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_106 :
    ltS210a_boxOk 10 ⟨11861, 11877, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_107 :
    ltS210a_boxOk 10 ⟨11877, 11893, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_108 :
    ltS210a_boxOk 10 ⟨11893, 11909, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_109 :
    ltS210a_boxOk 10 ⟨11909, 11925, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_110 :
    ltS210a_boxOk 10 ⟨11925, 11941, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_111 :
    ltS210a_boxOk 10 ⟨11941, 11957, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_112 :
    ltS210a_boxOk 10 ⟨11957, 11973, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_113 :
    ltS210a_boxOk 10 ⟨11973, 11989, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_114 :
    ltS210a_boxOk 10 ⟨11989, 12005, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_115 :
    ltS210a_boxOk 10 ⟨12005, 12021, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_116 :
    ltS210a_boxOk 10 ⟨12021, 12037, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_117 :
    ltS210a_boxOk 10 ⟨12037, 12053, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_118 :
    ltS210a_boxOk 10 ⟨12053, 12069, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_119 :
    ltS210a_boxOk 10 ⟨12069, 12085, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_120 :
    ltS210a_boxOk 10 ⟨12085, 12101, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_121 :
    ltS210a_boxOk 10 ⟨12101, 12117, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_122 :
    ltS210a_boxOk 10 ⟨12117, 12133, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_123 :
    ltS210a_boxOk 10 ⟨12133, 12149, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_124 :
    ltS210a_boxOk 10 ⟨12149, 12165, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_125 :
    ltS210a_boxOk 10 ⟨12165, 12181, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_126 :
    ltS210a_boxOk 10 ⟨12181, 12197, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_127 :
    ltS210a_boxOk 10 ⟨12197, 12213, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_128 :
    ltS210a_boxOk 10 ⟨12213, 12229, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_129 :
    ltS210a_boxOk 10 ⟨12229, 12245, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_130 :
    ltS210a_boxOk 10 ⟨12245, 12261, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_131 :
    ltS210a_boxOk 10 ⟨12261, 12277, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_132 :
    ltS210a_boxOk 10 ⟨12277, 12293, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_133 :
    ltS210a_boxOk 10 ⟨12293, 12309, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_134 :
    ltS210a_boxOk 10 ⟨12309, 12325, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_135 :
    ltS210a_boxOk 10 ⟨12325, 12341, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_136 :
    ltS210a_boxOk 10 ⟨12341, 12357, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_137 :
    ltS210a_boxOk 10 ⟨12357, 12373, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_138 :
    ltS210a_boxOk 10 ⟨12373, 12389, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_139 :
    ltS210a_boxOk 10 ⟨12389, 12405, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_140 :
    ltS210a_boxOk 10 ⟨12405, 12421, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_141 :
    ltS210a_boxOk 10 ⟨12421, 12437, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_142 :
    ltS210a_boxOk 10 ⟨12437, 12453, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_143 :
    ltS210a_boxOk 10 ⟨12453, 12469, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_144 :
    ltS210a_boxOk 10 ⟨12469, 12485, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_145 :
    ltS210a_boxOk 10 ⟨12485, 12501, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_146 :
    ltS210a_boxOk 10 ⟨12501, 12517, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_147 :
    ltS210a_boxOk 10 ⟨12517, 12533, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_148 :
    ltS210a_boxOk 10 ⟨12533, 12549, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_149 :
    ltS210a_boxOk 10 ⟨12549, 12565, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_150 :
    ltS210a_boxOk 10 ⟨12565, 12581, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_151 :
    ltS210a_boxOk 10 ⟨12581, 12597, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_152 :
    ltS210a_boxOk 10 ⟨12597, 12613, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_153 :
    ltS210a_boxOk 10 ⟨12613, 12629, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_154 :
    ltS210a_boxOk 10 ⟨12629, 12645, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_155 :
    ltS210a_boxOk 10 ⟨12645, 12661, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_156 :
    ltS210a_boxOk 10 ⟨12661, 12677, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_157 :
    ltS210a_boxOk 10 ⟨12677, 12693, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_158 :
    ltS210a_boxOk 10 ⟨12693, 12709, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_159 :
    ltS210a_boxOk 10 ⟨12709, 12725, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_160 :
    ltS210a_boxOk 10 ⟨12725, 12741, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_161 :
    ltS210a_boxOk 10 ⟨12741, 12757, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_162 :
    ltS210a_boxOk 10 ⟨12757, 12773, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_163 :
    ltS210a_boxOk 10 ⟨12773, 12789, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_164 :
    ltS210a_boxOk 10 ⟨12789, 12805, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_165 :
    ltS210a_boxOk 10 ⟨12805, 12821, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_166 :
    ltS210a_boxOk 10 ⟨12821, 12837, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_167 :
    ltS210a_boxOk 10 ⟨12837, 12853, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_168 :
    ltS210a_boxOk 10 ⟨12853, 12869, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_169 :
    ltS210a_boxOk 10 ⟨12869, 12885, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_170 :
    ltS210a_boxOk 10 ⟨12885, 12901, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_171 :
    ltS210a_boxOk 10 ⟨12901, 12917, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_172 :
    ltS210a_boxOk 10 ⟨12917, 12933, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_173 :
    ltS210a_boxOk 10 ⟨12933, 12949, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_174 :
    ltS210a_boxOk 10 ⟨12949, 12965, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_175 :
    ltS210a_boxOk 10 ⟨12965, 12981, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_176 :
    ltS210a_boxOk 10 ⟨12981, 13013, 1024, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_177 :
    ltS210a_boxOk 10 ⟨13013, 13045, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_178 :
    ltS210a_boxOk 10 ⟨13045, 13077, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_179 :
    ltS210a_boxOk 10 ⟨13077, 13109, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_180 :
    ltS210a_boxOk 10 ⟨13109, 13141, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_181 :
    ltS210a_boxOk 10 ⟨13141, 13173, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_182 :
    ltS210a_boxOk 10 ⟨13173, 13205, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_183 :
    ltS210a_boxOk 10 ⟨13205, 13237, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_184 :
    ltS210a_boxOk 10 ⟨13237, 13269, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_185 :
    ltS210a_boxOk 10 ⟨13269, 13301, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_186 :
    ltS210a_boxOk 10 ⟨13301, 13333, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_187 :
    ltS210a_boxOk 10 ⟨13333, 13365, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_188 :
    ltS210a_boxOk 10 ⟨13365, 13397, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_189 :
    ltS210a_boxOk 10 ⟨13397, 13429, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_190 :
    ltS210a_boxOk 10 ⟨13429, 13461, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_191 :
    ltS210a_boxOk 10 ⟨13461, 13493, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_192 :
    ltS210a_boxOk 10 ⟨13493, 13525, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_193 :
    ltS210a_boxOk 10 ⟨13525, 13557, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_194 :
    ltS210a_boxOk 10 ⟨13557, 13589, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_195 :
    ltS210a_boxOk 10 ⟨13589, 13621, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_196 :
    ltS210a_boxOk 10 ⟨13621, 13653, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_197 :
    ltS210a_boxOk 10 ⟨13653, 13685, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_198 :
    ltS210a_boxOk 10 ⟨13685, 13717, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_199 :
    ltS210a_boxOk 10 ⟨13717, 13749, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_200 :
    ltS210a_boxOk 10 ⟨13749, 13781, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_201 :
    ltS210a_boxOk 10 ⟨13781, 13813, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_202 :
    ltS210a_boxOk 10 ⟨13813, 13845, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_203 :
    ltS210a_boxOk 10 ⟨13845, 13877, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_204 :
    ltS210a_boxOk 10 ⟨13877, 13909, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_205 :
    ltS210a_boxOk 10 ⟨13909, 13941, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_206 :
    ltS210a_boxOk 10 ⟨13941, 13973, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_207 :
    ltS210a_boxOk 10 ⟨13973, 14005, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_208 :
    ltS210a_boxOk 10 ⟨14005, 14037, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_209 :
    ltS210a_boxOk 10 ⟨14037, 14069, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_210 :
    ltS210a_boxOk 10 ⟨14069, 14101, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_211 :
    ltS210a_boxOk 10 ⟨14101, 14133, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_212 :
    ltS210a_boxOk 10 ⟨14133, 14165, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_213 :
    ltS210a_boxOk 10 ⟨14165, 14197, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_214 :
    ltS210a_boxOk 10 ⟨14197, 14229, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_215 :
    ltS210a_boxOk 10 ⟨14229, 14293, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_216 :
    ltS210a_boxOk 10 ⟨14293, 14357, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_217 :
    ltS210a_boxOk 10 ⟨14357, 14421, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_218 :
    ltS210a_boxOk 10 ⟨14421, 14485, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_219 :
    ltS210a_boxOk 10 ⟨14485, 14549, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_220 :
    ltS210a_boxOk 10 ⟨14549, 14613, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_221 :
    ltS210a_boxOk 10 ⟨14613, 14677, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_222 :
    ltS210a_boxOk 10 ⟨14677, 14741, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_223 :
    ltS210a_boxOk 10 ⟨14741, 14805, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_224 :
    ltS210a_boxOk 10 ⟨14805, 14869, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_225 :
    ltS210a_boxOk 10 ⟨14869, 14933, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_226 :
    ltS210a_boxOk 10 ⟨14933, 14997, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_227 :
    ltS210a_boxOk 10 ⟨14997, 15061, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_228 :
    ltS210a_boxOk 10 ⟨15061, 15125, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_229 :
    ltS210a_boxOk 10 ⟨15125, 15189, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_230 :
    ltS210a_boxOk 10 ⟨15189, 15253, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_231 :
    ltS210a_boxOk 10 ⟨15253, 15317, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_232 :
    ltS210a_boxOk 10 ⟨15317, 15381, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_233 :
    ltS210a_boxOk 10 ⟨15381, 15445, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_234 :
    ltS210a_boxOk 10 ⟨15445, 15509, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_235 :
    ltS210a_boxOk 10 ⟨15509, 15573, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_236 :
    ltS210a_boxOk 10 ⟨15573, 15637, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_237 :
    ltS210a_boxOk 10 ⟨15637, 15701, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_238 :
    ltS210a_boxOk 10 ⟨15701, 15765, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_239 :
    ltS210a_boxOk 10 ⟨15765, 15829, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_240 :
    ltS210a_boxOk 10 ⟨15829, 15893, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_241 :
    ltS210a_boxOk 10 ⟨15893, 15957, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_242 :
    ltS210a_boxOk 10 ⟨15957, 16021, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_243 :
    ltS210a_boxOk 10 ⟨16021, 16085, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_244 :
    ltS210a_boxOk 10 ⟨16085, 16149, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_245 :
    ltS210a_boxOk 10 ⟨16149, 16213, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_246 :
    ltS210a_boxOk 10 ⟨16213, 16277, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_247 :
    ltS210a_boxOk 10 ⟨16277, 16405, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_248 :
    ltS210a_boxOk 10 ⟨16405, 16533, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_249 :
    ltS210a_boxOk 10 ⟨16533, 16661, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_250 :
    ltS210a_boxOk 10 ⟨16661, 16789, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_251 :
    ltS210a_boxOk 10 ⟨16789, 16917, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_252 :
    ltS210a_boxOk 10 ⟨16917, 17045, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_253 :
    ltS210a_boxOk 10 ⟨17045, 17173, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_254 :
    ltS210a_boxOk 10 ⟨17173, 17301, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_255 :
    ltS210a_boxOk 10 ⟨17301, 17429, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_256 :
    ltS210a_boxOk 10 ⟨17429, 17557, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_257 :
    ltS210a_boxOk 10 ⟨17557, 17685, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_258 :
    ltS210a_boxOk 10 ⟨17685, 17813, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_259 :
    ltS210a_boxOk 10 ⟨17813, 17941, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_260 :
    ltS210a_boxOk 10 ⟨17941, 18069, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_261 :
    ltS210a_boxOk 10 ⟨18069, 18197, 1024, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_262 :
    ltS210a_boxOk 10 ⟨18197, 18325, 1024, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_263 :
    ltS210a_boxOk 10 ⟨18325, 18453, 1024, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_264 :
    ltS210a_boxOk 10 ⟨18453, 18581, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_265 :
    ltS210a_boxOk 10 ⟨18581, 18709, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_266 :
    ltS210a_boxOk 10 ⟨18709, 18837, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_267 :
    ltS210a_boxOk 10 ⟨18837, 18965, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_268 :
    ltS210a_boxOk 10 ⟨18965, 19093, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_269 :
    ltS210a_boxOk 10 ⟨19093, 19221, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_270 :
    ltS210a_boxOk 10 ⟨19221, 19349, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_271 :
    ltS210a_boxOk 10 ⟨19349, 19477, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_272 :
    ltS210a_boxOk 10 ⟨19477, 19605, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_273 :
    ltS210a_boxOk 10 ⟨19605, 19733, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_274 :
    ltS210a_boxOk 10 ⟨19733, 19861, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_275 :
    ltS210a_boxOk 10 ⟨19861, 20117, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_276 :
    ltS210a_boxOk 10 ⟨20117, 20373, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_277 :
    ltS210a_boxOk 10 ⟨20373, 20629, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_278 :
    ltS210a_boxOk 10 ⟨20629, 20885, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_279 :
    ltS210a_boxOk 10 ⟨20885, 21141, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_280 :
    ltS210a_boxOk 10 ⟨21141, 21397, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_281 :
    ltS210a_boxOk 10 ⟨21397, 21653, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_282 :
    ltS210a_boxOk 10 ⟨21653, 21909, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_283 :
    ltS210a_boxOk 10 ⟨21909, 22165, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_284 :
    ltS210a_boxOk 10 ⟨22165, 22421, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_285 :
    ltS210a_boxOk 10 ⟨22421, 22677, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_286 :
    ltS210a_boxOk 10 ⟨22677, 22933, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_287 :
    ltS210a_boxOk 10 ⟨22933, 23189, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_288 :
    ltS210a_boxOk 10 ⟨23189, 23445, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_289 :
    ltS210a_boxOk 10 ⟨23445, 23701, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_290 :
    ltS210a_boxOk 10 ⟨23701, 23957, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_291 :
    ltS210a_boxOk 10 ⟨23957, 24213, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_292 :
    ltS210a_boxOk 10 ⟨24213, 24469, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_293 :
    ltS210a_boxOk 10 ⟨24469, 24725, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_294 :
    ltS210a_boxOk 10 ⟨24725, 24981, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_295 :
    ltS210a_boxOk 10 ⟨24981, 25237, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_296 :
    ltS210a_boxOk 10 ⟨25237, 25493, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_297 :
    ltS210a_boxOk 10 ⟨25493, 25749, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_298 :
    ltS210a_boxOk 10 ⟨25749, 26005, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_299 :
    ltS210a_boxOk 10 ⟨26005, 26517, 1024, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_300 :
    ltS210a_boxOk 10 ⟨26517, 27029, 1024, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_301 :
    ltS210a_boxOk 10 ⟨27029, 27541, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_302 :
    ltS210a_boxOk 10 ⟨27541, 28053, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_303 :
    ltS210a_boxOk 10 ⟨28053, 28565, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_304 :
    ltS210a_boxOk 10 ⟨28565, 29077, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_305 :
    ltS210a_boxOk 10 ⟨29077, 29589, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_306 :
    ltS210a_boxOk 10 ⟨29589, 30101, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_307 :
    ltS210a_boxOk 10 ⟨30101, 30613, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_308 :
    ltS210a_boxOk 10 ⟨30613, 31125, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_309 :
    ltS210a_boxOk 10 ⟨31125, 31637, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_310 :
    ltS210a_boxOk 10 ⟨31637, 32149, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_311 :
    ltS210a_boxOk 10 ⟨32149, 32661, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_312 :
    ltS210a_boxOk 10 ⟨32661, 33173, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_313 :
    ltS210a_boxOk 10 ⟨33173, 33685, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_314 :
    ltS210a_boxOk 10 ⟨33685, 34197, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_315 :
    ltS210a_boxOk 10 ⟨34197, 34709, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_316 :
    ltS210a_boxOk 10 ⟨34709, 35221, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_317 :
    ltS210a_boxOk 10 ⟨35221, 35733, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_318 :
    ltS210a_boxOk 10 ⟨35733, 36245, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_319 :
    ltS210a_boxOk 10 ⟨36245, 36757, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_320 :
    ltS210a_boxOk 10 ⟨36757, 37781, 1024, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_321 :
    ltS210a_boxOk 10 ⟨37781, 38805, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_322 :
    ltS210a_boxOk 10 ⟨38805, 39829, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_323 :
    ltS210a_boxOk 10 ⟨39829, 40853, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_324 :
    ltS210a_boxOk 10 ⟨40853, 41877, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_325 :
    ltS210a_boxOk 10 ⟨41877, 42901, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_326 :
    ltS210a_boxOk 10 ⟨42901, 43925, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_327 :
    ltS210a_boxOk 10 ⟨43925, 44949, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_328 :
    ltS210a_boxOk 10 ⟨44949, 45973, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_329 :
    ltS210a_boxOk 10 ⟨45973, 46997, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_330 :
    ltS210a_boxOk 10 ⟨46997, 48021, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_331 :
    ltS210a_boxOk 10 ⟨48021, 49045, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_332 :
    ltS210a_boxOk 10 ⟨49045, 50069, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_333 :
    ltS210a_boxOk 10 ⟨50069, 51093, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_334 :
    ltS210a_boxOk 10 ⟨51093, 52117, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_335 :
    ltS210a_boxOk 10 ⟨52117, 53141, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_336 :
    ltS210a_boxOk 10 ⟨53141, 54165, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_337 :
    ltS210a_boxOk 10 ⟨54165, 55189, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_338 :
    ltS210a_boxOk 10 ⟨55189, 56213, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_339 :
    ltS210a_boxOk 10 ⟨56213, 57237, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_340 :
    ltS210a_boxOk 10 ⟨57237, 59285, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_341 :
    ltS210a_boxOk 10 ⟨59285, 61440, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      10 60 1
      11393 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      10 60 1
      11 1 (ltS210a_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_59 <|
  hr
private theorem ltS210a_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      10 60 1
      12085 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      10 60 1
      11393 1024 (ltS210a_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_119 <|
  hr
private theorem ltS210a_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      10 60 1
      13109 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      10 60 1
      12085 1024 (ltS210a_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_179 <|
  hr
private theorem ltS210a_sp10_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      10 60 1
      15829 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      10 60 1
      13109 1024 (ltS210a_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_239 <|
  hr
private theorem ltS210a_sp10_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      10 60 1
      26517 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      10 60 1
      15829 1024 (ltS210a_sp10_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_299 <|
  hr
private theorem ltS210a_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      10 60 1
      26517 1024 ltS210a_sp10_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp10_341 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210a_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      10 60 1
      11 1 ltS210a_sp10_boxes = true :=
  ltS210a_sp10_ok_s0 <|
  ltS210a_sp10_ok_s1 <|
  ltS210a_sp10_ok_s2 <|
  ltS210a_sp10_ok_s3 <|
  ltS210a_sp10_ok_s4 <|
  ltS210a_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
