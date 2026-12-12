/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS28Core

/-!
# Single Spin Chunk 4 for `[0.505700, 0.505850] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS28` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS28_sp10_0 :
    ltS28_boxOk 10 ⟨5632, 5633, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_1 :
    ltS28_boxOk 10 ⟨5633, 5634, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_2 :
    ltS28_boxOk 10 ⟨5634, 5635, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_3 :
    ltS28_boxOk 10 ⟨5635, 5636, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_4 :
    ltS28_boxOk 10 ⟨5636, 5637, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_5 :
    ltS28_boxOk 10 ⟨5637, 5638, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_6 :
    ltS28_boxOk 10 ⟨5638, 5639, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_7 :
    ltS28_boxOk 10 ⟨5639, 5640, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_8 :
    ltS28_boxOk 10 ⟨5640, 5641, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_9 :
    ltS28_boxOk 10 ⟨5641, 5642, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_10 :
    ltS28_boxOk 10 ⟨5642, 5643, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_11 :
    ltS28_boxOk 10 ⟨11286, 11287, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_12 :
    ltS28_boxOk 10 ⟨11287, 11288, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_13 :
    ltS28_boxOk 10 ⟨11288, 11289, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_14 :
    ltS28_boxOk 10 ⟨11289, 11290, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_15 :
    ltS28_boxOk 10 ⟨11290, 11291, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_16 :
    ltS28_boxOk 10 ⟨11291, 11292, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_17 :
    ltS28_boxOk 10 ⟨11292, 11293, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_18 :
    ltS28_boxOk 10 ⟨11293, 11294, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_19 :
    ltS28_boxOk 10 ⟨11294, 11295, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_20 :
    ltS28_boxOk 10 ⟨11295, 11296, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_21 :
    ltS28_boxOk 10 ⟨11296, 11297, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_22 :
    ltS28_boxOk 10 ⟨11297, 11298, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_23 :
    ltS28_boxOk 10 ⟨11298, 11299, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_24 :
    ltS28_boxOk 10 ⟨11299, 11300, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_25 :
    ltS28_boxOk 10 ⟨11300, 11301, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_26 :
    ltS28_boxOk 10 ⟨11301, 11303, 1024, 25, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_27 :
    ltS28_boxOk 10 ⟨11303, 11305, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_28 :
    ltS28_boxOk 10 ⟨11305, 11307, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_29 :
    ltS28_boxOk 10 ⟨11307, 11309, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_30 :
    ltS28_boxOk 10 ⟨11309, 11311, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_31 :
    ltS28_boxOk 10 ⟨11311, 11313, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_32 :
    ltS28_boxOk 10 ⟨11313, 11315, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_33 :
    ltS28_boxOk 10 ⟨11315, 11317, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_34 :
    ltS28_boxOk 10 ⟨11317, 11319, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_35 :
    ltS28_boxOk 10 ⟨11319, 11321, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_36 :
    ltS28_boxOk 10 ⟨11321, 11323, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_37 :
    ltS28_boxOk 10 ⟨11323, 11325, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_38 :
    ltS28_boxOk 10 ⟨11325, 11327, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_39 :
    ltS28_boxOk 10 ⟨11327, 11331, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_40 :
    ltS28_boxOk 10 ⟨11331, 11335, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_41 :
    ltS28_boxOk 10 ⟨11335, 11339, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_42 :
    ltS28_boxOk 10 ⟨11339, 11343, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_43 :
    ltS28_boxOk 10 ⟨11343, 11347, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_44 :
    ltS28_boxOk 10 ⟨11347, 11351, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_45 :
    ltS28_boxOk 10 ⟨11351, 11355, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_46 :
    ltS28_boxOk 10 ⟨11355, 11359, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_47 :
    ltS28_boxOk 10 ⟨11359, 11363, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_48 :
    ltS28_boxOk 10 ⟨11363, 11367, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_49 :
    ltS28_boxOk 10 ⟨11367, 11371, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_50 :
    ltS28_boxOk 10 ⟨11371, 11375, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_51 :
    ltS28_boxOk 10 ⟨11375, 11379, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_52 :
    ltS28_boxOk 10 ⟨11379, 11383, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_53 :
    ltS28_boxOk 10 ⟨11383, 11387, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_54 :
    ltS28_boxOk 10 ⟨11387, 11391, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_55 :
    ltS28_boxOk 10 ⟨11391, 11395, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_56 :
    ltS28_boxOk 10 ⟨11395, 11399, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_57 :
    ltS28_boxOk 10 ⟨11399, 11407, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_58 :
    ltS28_boxOk 10 ⟨11407, 11415, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_59 :
    ltS28_boxOk 10 ⟨11415, 11423, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_60 :
    ltS28_boxOk 10 ⟨11423, 11431, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_61 :
    ltS28_boxOk 10 ⟨11431, 11439, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_62 :
    ltS28_boxOk 10 ⟨11439, 11447, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_63 :
    ltS28_boxOk 10 ⟨11447, 11455, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_64 :
    ltS28_boxOk 10 ⟨11455, 11463, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_65 :
    ltS28_boxOk 10 ⟨11463, 11471, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_66 :
    ltS28_boxOk 10 ⟨11471, 11479, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_67 :
    ltS28_boxOk 10 ⟨11479, 11487, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_68 :
    ltS28_boxOk 10 ⟨11487, 11495, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_69 :
    ltS28_boxOk 10 ⟨11495, 11503, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_70 :
    ltS28_boxOk 10 ⟨11503, 11511, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_71 :
    ltS28_boxOk 10 ⟨11511, 11519, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_72 :
    ltS28_boxOk 10 ⟨11519, 11527, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_73 :
    ltS28_boxOk 10 ⟨11527, 11535, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_74 :
    ltS28_boxOk 10 ⟨11535, 11543, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_75 :
    ltS28_boxOk 10 ⟨11543, 11551, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_76 :
    ltS28_boxOk 10 ⟨11551, 11559, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_77 :
    ltS28_boxOk 10 ⟨11559, 11567, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_78 :
    ltS28_boxOk 10 ⟨11567, 11575, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_79 :
    ltS28_boxOk 10 ⟨11575, 11583, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_80 :
    ltS28_boxOk 10 ⟨11583, 11591, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_81 :
    ltS28_boxOk 10 ⟨11591, 11599, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_82 :
    ltS28_boxOk 10 ⟨11599, 11607, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_83 :
    ltS28_boxOk 10 ⟨11607, 11615, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_84 :
    ltS28_boxOk 10 ⟨11615, 11623, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_85 :
    ltS28_boxOk 10 ⟨11623, 11631, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_86 :
    ltS28_boxOk 10 ⟨11631, 11639, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_87 :
    ltS28_boxOk 10 ⟨11639, 11647, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_88 :
    ltS28_boxOk 10 ⟨11647, 11655, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_89 :
    ltS28_boxOk 10 ⟨11655, 11671, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_90 :
    ltS28_boxOk 10 ⟨11671, 11687, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_91 :
    ltS28_boxOk 10 ⟨11687, 11703, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_92 :
    ltS28_boxOk 10 ⟨11703, 11719, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_93 :
    ltS28_boxOk 10 ⟨11719, 11735, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_94 :
    ltS28_boxOk 10 ⟨11735, 11751, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_95 :
    ltS28_boxOk 10 ⟨11751, 11767, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_96 :
    ltS28_boxOk 10 ⟨11767, 11783, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_97 :
    ltS28_boxOk 10 ⟨11783, 11799, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_98 :
    ltS28_boxOk 10 ⟨11799, 11815, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_99 :
    ltS28_boxOk 10 ⟨11815, 11831, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_100 :
    ltS28_boxOk 10 ⟨11831, 11847, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_101 :
    ltS28_boxOk 10 ⟨11847, 11863, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_102 :
    ltS28_boxOk 10 ⟨11863, 11879, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_103 :
    ltS28_boxOk 10 ⟨11879, 11895, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_104 :
    ltS28_boxOk 10 ⟨11895, 11911, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_105 :
    ltS28_boxOk 10 ⟨11911, 11927, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_106 :
    ltS28_boxOk 10 ⟨11927, 11943, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_107 :
    ltS28_boxOk 10 ⟨11943, 11959, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_108 :
    ltS28_boxOk 10 ⟨11959, 11975, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_109 :
    ltS28_boxOk 10 ⟨11975, 11991, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_110 :
    ltS28_boxOk 10 ⟨11991, 12007, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_111 :
    ltS28_boxOk 10 ⟨12007, 12023, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_112 :
    ltS28_boxOk 10 ⟨12023, 12039, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_113 :
    ltS28_boxOk 10 ⟨12039, 12055, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_114 :
    ltS28_boxOk 10 ⟨12055, 12071, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_115 :
    ltS28_boxOk 10 ⟨12071, 12087, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_116 :
    ltS28_boxOk 10 ⟨12087, 12103, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_117 :
    ltS28_boxOk 10 ⟨12103, 12119, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_118 :
    ltS28_boxOk 10 ⟨12119, 12135, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_119 :
    ltS28_boxOk 10 ⟨12135, 12151, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_120 :
    ltS28_boxOk 10 ⟨12151, 12167, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_121 :
    ltS28_boxOk 10 ⟨12167, 12183, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_122 :
    ltS28_boxOk 10 ⟨12183, 12199, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_123 :
    ltS28_boxOk 10 ⟨12199, 12215, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_124 :
    ltS28_boxOk 10 ⟨12215, 12231, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_125 :
    ltS28_boxOk 10 ⟨12231, 12247, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_126 :
    ltS28_boxOk 10 ⟨12247, 12263, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_127 :
    ltS28_boxOk 10 ⟨12263, 12279, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_128 :
    ltS28_boxOk 10 ⟨12279, 12295, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_129 :
    ltS28_boxOk 10 ⟨12295, 12311, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_130 :
    ltS28_boxOk 10 ⟨12311, 12327, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_131 :
    ltS28_boxOk 10 ⟨12327, 12343, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_132 :
    ltS28_boxOk 10 ⟨12343, 12359, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_133 :
    ltS28_boxOk 10 ⟨12359, 12375, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_134 :
    ltS28_boxOk 10 ⟨12375, 12391, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_135 :
    ltS28_boxOk 10 ⟨12391, 12407, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_136 :
    ltS28_boxOk 10 ⟨12407, 12423, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_137 :
    ltS28_boxOk 10 ⟨12423, 12439, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_138 :
    ltS28_boxOk 10 ⟨12439, 12455, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_139 :
    ltS28_boxOk 10 ⟨12455, 12471, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_140 :
    ltS28_boxOk 10 ⟨12471, 12487, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_141 :
    ltS28_boxOk 10 ⟨12487, 12503, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_142 :
    ltS28_boxOk 10 ⟨12503, 12519, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_143 :
    ltS28_boxOk 10 ⟨12519, 12535, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_144 :
    ltS28_boxOk 10 ⟨12535, 12551, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_145 :
    ltS28_boxOk 10 ⟨12551, 12567, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_146 :
    ltS28_boxOk 10 ⟨12567, 12583, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_147 :
    ltS28_boxOk 10 ⟨12583, 12599, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_148 :
    ltS28_boxOk 10 ⟨12599, 12615, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_149 :
    ltS28_boxOk 10 ⟨12615, 12631, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_150 :
    ltS28_boxOk 10 ⟨12631, 12647, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_151 :
    ltS28_boxOk 10 ⟨12647, 12663, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_152 :
    ltS28_boxOk 10 ⟨12663, 12679, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_153 :
    ltS28_boxOk 10 ⟨12679, 12695, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_154 :
    ltS28_boxOk 10 ⟨12695, 12711, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_155 :
    ltS28_boxOk 10 ⟨12711, 12727, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_156 :
    ltS28_boxOk 10 ⟨12727, 12743, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_157 :
    ltS28_boxOk 10 ⟨12743, 12759, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_158 :
    ltS28_boxOk 10 ⟨12759, 12775, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_159 :
    ltS28_boxOk 10 ⟨12775, 12791, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_160 :
    ltS28_boxOk 10 ⟨12791, 12807, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_161 :
    ltS28_boxOk 10 ⟨12807, 12823, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_162 :
    ltS28_boxOk 10 ⟨12823, 12839, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_163 :
    ltS28_boxOk 10 ⟨12839, 12855, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_164 :
    ltS28_boxOk 10 ⟨12855, 12871, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_165 :
    ltS28_boxOk 10 ⟨12871, 12887, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_166 :
    ltS28_boxOk 10 ⟨12887, 12903, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_167 :
    ltS28_boxOk 10 ⟨12903, 12919, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_168 :
    ltS28_boxOk 10 ⟨12919, 12935, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_169 :
    ltS28_boxOk 10 ⟨12935, 12951, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_170 :
    ltS28_boxOk 10 ⟨12951, 12967, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_171 :
    ltS28_boxOk 10 ⟨12967, 12983, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_172 :
    ltS28_boxOk 10 ⟨12983, 13015, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_173 :
    ltS28_boxOk 10 ⟨13015, 13047, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_174 :
    ltS28_boxOk 10 ⟨13047, 13079, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_175 :
    ltS28_boxOk 10 ⟨13079, 13111, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_176 :
    ltS28_boxOk 10 ⟨13111, 13143, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_177 :
    ltS28_boxOk 10 ⟨13143, 13175, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_178 :
    ltS28_boxOk 10 ⟨13175, 13207, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_179 :
    ltS28_boxOk 10 ⟨13207, 13239, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_180 :
    ltS28_boxOk 10 ⟨13239, 13271, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_181 :
    ltS28_boxOk 10 ⟨13271, 13303, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_182 :
    ltS28_boxOk 10 ⟨13303, 13335, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_183 :
    ltS28_boxOk 10 ⟨13335, 13367, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_184 :
    ltS28_boxOk 10 ⟨13367, 13399, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_185 :
    ltS28_boxOk 10 ⟨13399, 13431, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_186 :
    ltS28_boxOk 10 ⟨13431, 13463, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_187 :
    ltS28_boxOk 10 ⟨13463, 13495, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_188 :
    ltS28_boxOk 10 ⟨13495, 13527, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_189 :
    ltS28_boxOk 10 ⟨13527, 13559, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_190 :
    ltS28_boxOk 10 ⟨13559, 13591, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_191 :
    ltS28_boxOk 10 ⟨13591, 13623, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_192 :
    ltS28_boxOk 10 ⟨13623, 13655, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_193 :
    ltS28_boxOk 10 ⟨13655, 13687, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_194 :
    ltS28_boxOk 10 ⟨13687, 13719, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_195 :
    ltS28_boxOk 10 ⟨13719, 13751, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_196 :
    ltS28_boxOk 10 ⟨13751, 13783, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_197 :
    ltS28_boxOk 10 ⟨13783, 13815, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_198 :
    ltS28_boxOk 10 ⟨13815, 13847, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_199 :
    ltS28_boxOk 10 ⟨13847, 13879, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_200 :
    ltS28_boxOk 10 ⟨13879, 13911, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_201 :
    ltS28_boxOk 10 ⟨13911, 13943, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_202 :
    ltS28_boxOk 10 ⟨13943, 13975, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_203 :
    ltS28_boxOk 10 ⟨13975, 14007, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_204 :
    ltS28_boxOk 10 ⟨14007, 14039, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_205 :
    ltS28_boxOk 10 ⟨14039, 14071, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_206 :
    ltS28_boxOk 10 ⟨14071, 14103, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_207 :
    ltS28_boxOk 10 ⟨14103, 14135, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_208 :
    ltS28_boxOk 10 ⟨14135, 14167, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_209 :
    ltS28_boxOk 10 ⟨14167, 14199, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_210 :
    ltS28_boxOk 10 ⟨14199, 14231, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_211 :
    ltS28_boxOk 10 ⟨14231, 14295, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_212 :
    ltS28_boxOk 10 ⟨14295, 14359, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_213 :
    ltS28_boxOk 10 ⟨14359, 14423, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_214 :
    ltS28_boxOk 10 ⟨14423, 14487, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_215 :
    ltS28_boxOk 10 ⟨14487, 14551, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_216 :
    ltS28_boxOk 10 ⟨14551, 14615, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_217 :
    ltS28_boxOk 10 ⟨14615, 14679, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_218 :
    ltS28_boxOk 10 ⟨14679, 14743, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_219 :
    ltS28_boxOk 10 ⟨14743, 14807, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_220 :
    ltS28_boxOk 10 ⟨14807, 14871, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_221 :
    ltS28_boxOk 10 ⟨14871, 14935, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_222 :
    ltS28_boxOk 10 ⟨14935, 14999, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_223 :
    ltS28_boxOk 10 ⟨14999, 15063, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_224 :
    ltS28_boxOk 10 ⟨15063, 15127, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_225 :
    ltS28_boxOk 10 ⟨15127, 15191, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_226 :
    ltS28_boxOk 10 ⟨15191, 15255, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_227 :
    ltS28_boxOk 10 ⟨15255, 15319, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_228 :
    ltS28_boxOk 10 ⟨15319, 15383, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_229 :
    ltS28_boxOk 10 ⟨15383, 15447, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_230 :
    ltS28_boxOk 10 ⟨15447, 15511, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_231 :
    ltS28_boxOk 10 ⟨15511, 15575, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_232 :
    ltS28_boxOk 10 ⟨15575, 15639, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_233 :
    ltS28_boxOk 10 ⟨15639, 15703, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_234 :
    ltS28_boxOk 10 ⟨15703, 15767, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_235 :
    ltS28_boxOk 10 ⟨15767, 15831, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_236 :
    ltS28_boxOk 10 ⟨15831, 15895, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_237 :
    ltS28_boxOk 10 ⟨15895, 15959, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_238 :
    ltS28_boxOk 10 ⟨15959, 16023, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_239 :
    ltS28_boxOk 10 ⟨16023, 16087, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_240 :
    ltS28_boxOk 10 ⟨16087, 16151, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_241 :
    ltS28_boxOk 10 ⟨16151, 16215, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_242 :
    ltS28_boxOk 10 ⟨16215, 16279, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_243 :
    ltS28_boxOk 10 ⟨16279, 16407, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_244 :
    ltS28_boxOk 10 ⟨16407, 16535, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_245 :
    ltS28_boxOk 10 ⟨16535, 16663, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_246 :
    ltS28_boxOk 10 ⟨16663, 16791, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_247 :
    ltS28_boxOk 10 ⟨16791, 16919, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_248 :
    ltS28_boxOk 10 ⟨16919, 17047, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_249 :
    ltS28_boxOk 10 ⟨17047, 17175, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_250 :
    ltS28_boxOk 10 ⟨17175, 17303, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_251 :
    ltS28_boxOk 10 ⟨17303, 17431, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_252 :
    ltS28_boxOk 10 ⟨17431, 17559, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_253 :
    ltS28_boxOk 10 ⟨17559, 17687, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_254 :
    ltS28_boxOk 10 ⟨17687, 17815, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_255 :
    ltS28_boxOk 10 ⟨17815, 17943, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_256 :
    ltS28_boxOk 10 ⟨17943, 18071, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_257 :
    ltS28_boxOk 10 ⟨18071, 18199, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_258 :
    ltS28_boxOk 10 ⟨18199, 18327, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_259 :
    ltS28_boxOk 10 ⟨18327, 18455, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_260 :
    ltS28_boxOk 10 ⟨18455, 18583, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_261 :
    ltS28_boxOk 10 ⟨18583, 18711, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_262 :
    ltS28_boxOk 10 ⟨18711, 18839, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_263 :
    ltS28_boxOk 10 ⟨18839, 18967, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_264 :
    ltS28_boxOk 10 ⟨18967, 19095, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_265 :
    ltS28_boxOk 10 ⟨19095, 19223, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_266 :
    ltS28_boxOk 10 ⟨19223, 19351, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_267 :
    ltS28_boxOk 10 ⟨19351, 19479, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_268 :
    ltS28_boxOk 10 ⟨19479, 19607, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_269 :
    ltS28_boxOk 10 ⟨19607, 19735, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_270 :
    ltS28_boxOk 10 ⟨19735, 19863, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_271 :
    ltS28_boxOk 10 ⟨19863, 20119, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_272 :
    ltS28_boxOk 10 ⟨20119, 20375, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_273 :
    ltS28_boxOk 10 ⟨20375, 20631, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_274 :
    ltS28_boxOk 10 ⟨20631, 20887, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_275 :
    ltS28_boxOk 10 ⟨20887, 21143, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_276 :
    ltS28_boxOk 10 ⟨21143, 21399, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_277 :
    ltS28_boxOk 10 ⟨21399, 21655, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_278 :
    ltS28_boxOk 10 ⟨21655, 21911, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_279 :
    ltS28_boxOk 10 ⟨21911, 22167, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_280 :
    ltS28_boxOk 10 ⟨22167, 22423, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_281 :
    ltS28_boxOk 10 ⟨22423, 22679, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_282 :
    ltS28_boxOk 10 ⟨22679, 22935, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_283 :
    ltS28_boxOk 10 ⟨22935, 23191, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_284 :
    ltS28_boxOk 10 ⟨23191, 23447, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_285 :
    ltS28_boxOk 10 ⟨23447, 23703, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_286 :
    ltS28_boxOk 10 ⟨23703, 23959, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_287 :
    ltS28_boxOk 10 ⟨23959, 24215, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_288 :
    ltS28_boxOk 10 ⟨24215, 24471, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_289 :
    ltS28_boxOk 10 ⟨24471, 24727, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_290 :
    ltS28_boxOk 10 ⟨24727, 24983, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_291 :
    ltS28_boxOk 10 ⟨24983, 25239, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_292 :
    ltS28_boxOk 10 ⟨25239, 25495, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_293 :
    ltS28_boxOk 10 ⟨25495, 25751, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_294 :
    ltS28_boxOk 10 ⟨25751, 26007, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_295 :
    ltS28_boxOk 10 ⟨26007, 26519, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_296 :
    ltS28_boxOk 10 ⟨26519, 27031, 1024, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_297 :
    ltS28_boxOk 10 ⟨27031, 27543, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_298 :
    ltS28_boxOk 10 ⟨27543, 28055, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_299 :
    ltS28_boxOk 10 ⟨28055, 28567, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_300 :
    ltS28_boxOk 10 ⟨28567, 29079, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_301 :
    ltS28_boxOk 10 ⟨29079, 29591, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_302 :
    ltS28_boxOk 10 ⟨29591, 30103, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_303 :
    ltS28_boxOk 10 ⟨30103, 30615, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_304 :
    ltS28_boxOk 10 ⟨30615, 31127, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_305 :
    ltS28_boxOk 10 ⟨31127, 31639, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_306 :
    ltS28_boxOk 10 ⟨31639, 32151, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_307 :
    ltS28_boxOk 10 ⟨32151, 32663, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_308 :
    ltS28_boxOk 10 ⟨32663, 33175, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_309 :
    ltS28_boxOk 10 ⟨33175, 33687, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_310 :
    ltS28_boxOk 10 ⟨33687, 34199, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_311 :
    ltS28_boxOk 10 ⟨34199, 34711, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_312 :
    ltS28_boxOk 10 ⟨34711, 35223, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_313 :
    ltS28_boxOk 10 ⟨35223, 35735, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_314 :
    ltS28_boxOk 10 ⟨35735, 36247, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_315 :
    ltS28_boxOk 10 ⟨36247, 36759, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_316 :
    ltS28_boxOk 10 ⟨36759, 37783, 1024, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_317 :
    ltS28_boxOk 10 ⟨37783, 38807, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_318 :
    ltS28_boxOk 10 ⟨38807, 39831, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_319 :
    ltS28_boxOk 10 ⟨39831, 40855, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_320 :
    ltS28_boxOk 10 ⟨40855, 41879, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_321 :
    ltS28_boxOk 10 ⟨41879, 42903, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_322 :
    ltS28_boxOk 10 ⟨42903, 43927, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_323 :
    ltS28_boxOk 10 ⟨43927, 44951, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_324 :
    ltS28_boxOk 10 ⟨44951, 45975, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_325 :
    ltS28_boxOk 10 ⟨45975, 46999, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_326 :
    ltS28_boxOk 10 ⟨46999, 48023, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_327 :
    ltS28_boxOk 10 ⟨48023, 49047, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_328 :
    ltS28_boxOk 10 ⟨49047, 50071, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_329 :
    ltS28_boxOk 10 ⟨50071, 51095, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_330 :
    ltS28_boxOk 10 ⟨51095, 52119, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_331 :
    ltS28_boxOk 10 ⟨52119, 53143, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_332 :
    ltS28_boxOk 10 ⟨53143, 54167, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_333 :
    ltS28_boxOk 10 ⟨54167, 55191, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_334 :
    ltS28_boxOk 10 ⟨55191, 56215, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_335 :
    ltS28_boxOk 10 ⟨56215, 57239, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_336 :
    ltS28_boxOk 10 ⟨57239, 59287, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_337 :
    ltS28_boxOk 10 ⟨59287, 61440, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      10 60 1
      11423 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      10 60 1
      11 1 (ltS28_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_59 <|
  hr
private theorem ltS28_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      10 60 1
      12151 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      10 60 1
      11423 1024 (ltS28_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_119 <|
  hr
private theorem ltS28_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      10 60 1
      13239 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      10 60 1
      12151 1024 (ltS28_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_179 <|
  hr
private theorem ltS28_sp10_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      10 60 1
      16087 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      10 60 1
      13239 1024 (ltS28_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_239 <|
  hr
private theorem ltS28_sp10_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      10 60 1
      28567 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      10 60 1
      16087 1024 (ltS28_sp10_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_299 <|
  hr
private theorem ltS28_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      10 60 1
      28567 1024 ltS28_sp10_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp10_337 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS28_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      10 60 1
      11 1 ltS28_sp10_boxes = true :=
  ltS28_sp10_ok_s0 <|
  ltS28_sp10_ok_s1 <|
  ltS28_sp10_ok_s2 <|
  ltS28_sp10_ok_s3 <|
  ltS28_sp10_ok_s4 <|
  ltS28_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
