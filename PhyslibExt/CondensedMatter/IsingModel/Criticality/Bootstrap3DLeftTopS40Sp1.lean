/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS40Core

/-!
# Single Spin Chunk 1 for `[0.50900, 0.50975] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS40` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS40_sp4_0 :
    ltS40_boxOk 4 ⟨10240, 10241, 2048, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_1 :
    ltS40_boxOk 4 ⟨10241, 10243, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_2 :
    ltS40_boxOk 4 ⟨10243, 10247, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_3 :
    ltS40_boxOk 4 ⟨10247, 10255, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_4 :
    ltS40_boxOk 4 ⟨10255, 10263, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_5 :
    ltS40_boxOk 4 ⟨10263, 10279, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_6 :
    ltS40_boxOk 4 ⟨10279, 10295, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_7 :
    ltS40_boxOk 4 ⟨10295, 10311, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_8 :
    ltS40_boxOk 4 ⟨10311, 10327, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_9 :
    ltS40_boxOk 4 ⟨10327, 10343, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_10 :
    ltS40_boxOk 4 ⟨10343, 10359, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_11 :
    ltS40_boxOk 4 ⟨10359, 10375, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_12 :
    ltS40_boxOk 4 ⟨10375, 10391, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_13 :
    ltS40_boxOk 4 ⟨10391, 10407, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_14 :
    ltS40_boxOk 4 ⟨10407, 10439, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_15 :
    ltS40_boxOk 4 ⟨10439, 10471, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_16 :
    ltS40_boxOk 4 ⟨10471, 10503, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_17 :
    ltS40_boxOk 4 ⟨10503, 10535, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_18 :
    ltS40_boxOk 4 ⟨10535, 10567, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_19 :
    ltS40_boxOk 4 ⟨10567, 10599, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_20 :
    ltS40_boxOk 4 ⟨10599, 10631, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_21 :
    ltS40_boxOk 4 ⟨10631, 10663, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_22 :
    ltS40_boxOk 4 ⟨10663, 10695, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_23 :
    ltS40_boxOk 4 ⟨10695, 10727, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_24 :
    ltS40_boxOk 4 ⟨10727, 10759, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_25 :
    ltS40_boxOk 4 ⟨10759, 10791, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_26 :
    ltS40_boxOk 4 ⟨10791, 10823, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_27 :
    ltS40_boxOk 4 ⟨10823, 10855, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_28 :
    ltS40_boxOk 4 ⟨10855, 10887, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_29 :
    ltS40_boxOk 4 ⟨10887, 10919, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_30 :
    ltS40_boxOk 4 ⟨10919, 10951, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_31 :
    ltS40_boxOk 4 ⟨10951, 10983, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_32 :
    ltS40_boxOk 4 ⟨10983, 11015, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_33 :
    ltS40_boxOk 4 ⟨11015, 11047, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_34 :
    ltS40_boxOk 4 ⟨11047, 11079, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_35 :
    ltS40_boxOk 4 ⟨11079, 11111, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_36 :
    ltS40_boxOk 4 ⟨11111, 11143, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_37 :
    ltS40_boxOk 4 ⟨11143, 11175, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_38 :
    ltS40_boxOk 4 ⟨11175, 11207, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_39 :
    ltS40_boxOk 4 ⟨11207, 11239, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_40 :
    ltS40_boxOk 4 ⟨11239, 11271, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_41 :
    ltS40_boxOk 4 ⟨11271, 11303, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_42 :
    ltS40_boxOk 4 ⟨11303, 11335, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_43 :
    ltS40_boxOk 4 ⟨11335, 11367, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_44 :
    ltS40_boxOk 4 ⟨11367, 11399, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_45 :
    ltS40_boxOk 4 ⟨11399, 11431, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_46 :
    ltS40_boxOk 4 ⟨11431, 11463, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_47 :
    ltS40_boxOk 4 ⟨11463, 11495, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_48 :
    ltS40_boxOk 4 ⟨11495, 11527, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_49 :
    ltS40_boxOk 4 ⟨11527, 11559, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_50 :
    ltS40_boxOk 4 ⟨11559, 11591, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_51 :
    ltS40_boxOk 4 ⟨11591, 11623, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_52 :
    ltS40_boxOk 4 ⟨11623, 11655, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_53 :
    ltS40_boxOk 4 ⟨11655, 11687, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_54 :
    ltS40_boxOk 4 ⟨11687, 11719, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_55 :
    ltS40_boxOk 4 ⟨11719, 11751, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_56 :
    ltS40_boxOk 4 ⟨11751, 11783, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_57 :
    ltS40_boxOk 4 ⟨11783, 11815, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_58 :
    ltS40_boxOk 4 ⟨11815, 11847, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_59 :
    ltS40_boxOk 4 ⟨11847, 11879, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_60 :
    ltS40_boxOk 4 ⟨11879, 11911, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_61 :
    ltS40_boxOk 4 ⟨11911, 11943, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_62 :
    ltS40_boxOk 4 ⟨11943, 11975, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_63 :
    ltS40_boxOk 4 ⟨11975, 12007, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_64 :
    ltS40_boxOk 4 ⟨12007, 12039, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_65 :
    ltS40_boxOk 4 ⟨12039, 12071, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_66 :
    ltS40_boxOk 4 ⟨12071, 12103, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_67 :
    ltS40_boxOk 4 ⟨12103, 12135, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_68 :
    ltS40_boxOk 4 ⟨12135, 12167, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_69 :
    ltS40_boxOk 4 ⟨12167, 12199, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_70 :
    ltS40_boxOk 4 ⟨12199, 12231, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_71 :
    ltS40_boxOk 4 ⟨12231, 12263, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_72 :
    ltS40_boxOk 4 ⟨12263, 12295, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_73 :
    ltS40_boxOk 4 ⟨12295, 12327, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_74 :
    ltS40_boxOk 4 ⟨12327, 12359, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_75 :
    ltS40_boxOk 4 ⟨12359, 12391, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_76 :
    ltS40_boxOk 4 ⟨12391, 12423, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_77 :
    ltS40_boxOk 4 ⟨12423, 12455, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_78 :
    ltS40_boxOk 4 ⟨12455, 12487, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_79 :
    ltS40_boxOk 4 ⟨12487, 12519, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_80 :
    ltS40_boxOk 4 ⟨12519, 12551, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_81 :
    ltS40_boxOk 4 ⟨12551, 12583, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_82 :
    ltS40_boxOk 4 ⟨12583, 12615, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_83 :
    ltS40_boxOk 4 ⟨12615, 12647, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_84 :
    ltS40_boxOk 4 ⟨12647, 12679, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_85 :
    ltS40_boxOk 4 ⟨12679, 12711, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_86 :
    ltS40_boxOk 4 ⟨12711, 12743, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_87 :
    ltS40_boxOk 4 ⟨12743, 12775, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_88 :
    ltS40_boxOk 4 ⟨12775, 12807, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_89 :
    ltS40_boxOk 4 ⟨12807, 12839, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_90 :
    ltS40_boxOk 4 ⟨12839, 12871, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_91 :
    ltS40_boxOk 4 ⟨12871, 12903, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_92 :
    ltS40_boxOk 4 ⟨12903, 12935, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_93 :
    ltS40_boxOk 4 ⟨12935, 12967, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_94 :
    ltS40_boxOk 4 ⟨12967, 12999, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_95 :
    ltS40_boxOk 4 ⟨12999, 13031, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_96 :
    ltS40_boxOk 4 ⟨13031, 13063, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_97 :
    ltS40_boxOk 4 ⟨13063, 13095, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_98 :
    ltS40_boxOk 4 ⟨13095, 13127, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_99 :
    ltS40_boxOk 4 ⟨13127, 13159, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_100 :
    ltS40_boxOk 4 ⟨13159, 13191, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_101 :
    ltS40_boxOk 4 ⟨13191, 13223, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_102 :
    ltS40_boxOk 4 ⟨13223, 13255, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_103 :
    ltS40_boxOk 4 ⟨13255, 13287, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_104 :
    ltS40_boxOk 4 ⟨13287, 13319, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_105 :
    ltS40_boxOk 4 ⟨13319, 13351, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_106 :
    ltS40_boxOk 4 ⟨13351, 13383, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_107 :
    ltS40_boxOk 4 ⟨13383, 13415, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_108 :
    ltS40_boxOk 4 ⟨13415, 13447, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_109 :
    ltS40_boxOk 4 ⟨13447, 13479, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_110 :
    ltS40_boxOk 4 ⟨13479, 13511, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_111 :
    ltS40_boxOk 4 ⟨13511, 13543, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_112 :
    ltS40_boxOk 4 ⟨13543, 13575, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_113 :
    ltS40_boxOk 4 ⟨13575, 13607, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_114 :
    ltS40_boxOk 4 ⟨13607, 13639, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_115 :
    ltS40_boxOk 4 ⟨13639, 13671, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_116 :
    ltS40_boxOk 4 ⟨13671, 13703, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_117 :
    ltS40_boxOk 4 ⟨13703, 13735, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_118 :
    ltS40_boxOk 4 ⟨13735, 13767, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_119 :
    ltS40_boxOk 4 ⟨13767, 13799, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_120 :
    ltS40_boxOk 4 ⟨13799, 13831, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_121 :
    ltS40_boxOk 4 ⟨13831, 13863, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_122 :
    ltS40_boxOk 4 ⟨13863, 13895, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_123 :
    ltS40_boxOk 4 ⟨13895, 13927, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_124 :
    ltS40_boxOk 4 ⟨13927, 13959, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_125 :
    ltS40_boxOk 4 ⟨13959, 13991, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_126 :
    ltS40_boxOk 4 ⟨13991, 14023, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_127 :
    ltS40_boxOk 4 ⟨14023, 14055, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_128 :
    ltS40_boxOk 4 ⟨14055, 14087, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_129 :
    ltS40_boxOk 4 ⟨14087, 14119, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_130 :
    ltS40_boxOk 4 ⟨14119, 14151, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_131 :
    ltS40_boxOk 4 ⟨14151, 14183, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_132 :
    ltS40_boxOk 4 ⟨14183, 14215, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_133 :
    ltS40_boxOk 4 ⟨14215, 14247, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_134 :
    ltS40_boxOk 4 ⟨14247, 14279, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_135 :
    ltS40_boxOk 4 ⟨14279, 14311, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_136 :
    ltS40_boxOk 4 ⟨14311, 14343, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_137 :
    ltS40_boxOk 4 ⟨14343, 14375, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_138 :
    ltS40_boxOk 4 ⟨14375, 14407, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_139 :
    ltS40_boxOk 4 ⟨14407, 14439, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_140 :
    ltS40_boxOk 4 ⟨14439, 14471, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_141 :
    ltS40_boxOk 4 ⟨14471, 14503, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_142 :
    ltS40_boxOk 4 ⟨14503, 14535, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_143 :
    ltS40_boxOk 4 ⟨14535, 14567, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_144 :
    ltS40_boxOk 4 ⟨14567, 14599, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_145 :
    ltS40_boxOk 4 ⟨14599, 14631, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_146 :
    ltS40_boxOk 4 ⟨14631, 14663, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_147 :
    ltS40_boxOk 4 ⟨14663, 14695, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_148 :
    ltS40_boxOk 4 ⟨14695, 14727, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_149 :
    ltS40_boxOk 4 ⟨14727, 14759, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_150 :
    ltS40_boxOk 4 ⟨14759, 14791, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_151 :
    ltS40_boxOk 4 ⟨14791, 14823, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_152 :
    ltS40_boxOk 4 ⟨14823, 14855, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_153 :
    ltS40_boxOk 4 ⟨14855, 14887, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_154 :
    ltS40_boxOk 4 ⟨14887, 14919, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_155 :
    ltS40_boxOk 4 ⟨14919, 14951, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_156 :
    ltS40_boxOk 4 ⟨14951, 14983, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_157 :
    ltS40_boxOk 4 ⟨14983, 15015, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_158 :
    ltS40_boxOk 4 ⟨15015, 15047, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_159 :
    ltS40_boxOk 4 ⟨15047, 15079, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_160 :
    ltS40_boxOk 4 ⟨15079, 15111, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_161 :
    ltS40_boxOk 4 ⟨15111, 15143, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_162 :
    ltS40_boxOk 4 ⟨15143, 15175, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_163 :
    ltS40_boxOk 4 ⟨15175, 15207, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_164 :
    ltS40_boxOk 4 ⟨15207, 15239, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_165 :
    ltS40_boxOk 4 ⟨15239, 15271, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_166 :
    ltS40_boxOk 4 ⟨15271, 15303, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_167 :
    ltS40_boxOk 4 ⟨15303, 15335, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_168 :
    ltS40_boxOk 4 ⟨15335, 15367, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_169 :
    ltS40_boxOk 4 ⟨15367, 15399, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_170 :
    ltS40_boxOk 4 ⟨15399, 15431, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_171 :
    ltS40_boxOk 4 ⟨15431, 15463, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_172 :
    ltS40_boxOk 4 ⟨15463, 15527, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_173 :
    ltS40_boxOk 4 ⟨15527, 15591, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_174 :
    ltS40_boxOk 4 ⟨15591, 15655, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_175 :
    ltS40_boxOk 4 ⟨15655, 15719, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_176 :
    ltS40_boxOk 4 ⟨15719, 15783, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_177 :
    ltS40_boxOk 4 ⟨15783, 15847, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_178 :
    ltS40_boxOk 4 ⟨15847, 15911, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_179 :
    ltS40_boxOk 4 ⟨15911, 15975, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_180 :
    ltS40_boxOk 4 ⟨15975, 16039, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_181 :
    ltS40_boxOk 4 ⟨16039, 16103, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_182 :
    ltS40_boxOk 4 ⟨16103, 16167, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_183 :
    ltS40_boxOk 4 ⟨16167, 16231, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_184 :
    ltS40_boxOk 4 ⟨16231, 16295, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_185 :
    ltS40_boxOk 4 ⟨16295, 16359, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_186 :
    ltS40_boxOk 4 ⟨16359, 16423, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_187 :
    ltS40_boxOk 4 ⟨16423, 16487, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_188 :
    ltS40_boxOk 4 ⟨16487, 16551, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_189 :
    ltS40_boxOk 4 ⟨16551, 16615, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_190 :
    ltS40_boxOk 4 ⟨16615, 16679, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_191 :
    ltS40_boxOk 4 ⟨16679, 16743, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_192 :
    ltS40_boxOk 4 ⟨16743, 16807, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_193 :
    ltS40_boxOk 4 ⟨16807, 16871, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_194 :
    ltS40_boxOk 4 ⟨16871, 16935, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_195 :
    ltS40_boxOk 4 ⟨16935, 16999, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_196 :
    ltS40_boxOk 4 ⟨16999, 17063, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_197 :
    ltS40_boxOk 4 ⟨17063, 17127, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_198 :
    ltS40_boxOk 4 ⟨17127, 17191, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_199 :
    ltS40_boxOk 4 ⟨17191, 17255, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_200 :
    ltS40_boxOk 4 ⟨17255, 17319, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_201 :
    ltS40_boxOk 4 ⟨17319, 17383, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_202 :
    ltS40_boxOk 4 ⟨17383, 17447, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_203 :
    ltS40_boxOk 4 ⟨17447, 17575, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_204 :
    ltS40_boxOk 4 ⟨17575, 17703, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_205 :
    ltS40_boxOk 4 ⟨17703, 17831, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_206 :
    ltS40_boxOk 4 ⟨17831, 17959, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_207 :
    ltS40_boxOk 4 ⟨17959, 18087, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_208 :
    ltS40_boxOk 4 ⟨18087, 18215, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_209 :
    ltS40_boxOk 4 ⟨18215, 18343, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_210 :
    ltS40_boxOk 4 ⟨18343, 18471, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_211 :
    ltS40_boxOk 4 ⟨18471, 18599, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_212 :
    ltS40_boxOk 4 ⟨18599, 18727, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_213 :
    ltS40_boxOk 4 ⟨18727, 18855, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_214 :
    ltS40_boxOk 4 ⟨18855, 18983, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_215 :
    ltS40_boxOk 4 ⟨18983, 19111, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_216 :
    ltS40_boxOk 4 ⟨19111, 19239, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_217 :
    ltS40_boxOk 4 ⟨19239, 19367, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_218 :
    ltS40_boxOk 4 ⟨19367, 19495, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_219 :
    ltS40_boxOk 4 ⟨19495, 19623, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_220 :
    ltS40_boxOk 4 ⟨19623, 19751, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_221 :
    ltS40_boxOk 4 ⟨19751, 19879, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_222 :
    ltS40_boxOk 4 ⟨19879, 20007, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_223 :
    ltS40_boxOk 4 ⟨20007, 20135, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_224 :
    ltS40_boxOk 4 ⟨20135, 20263, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_225 :
    ltS40_boxOk 4 ⟨20263, 20391, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_226 :
    ltS40_boxOk 4 ⟨20391, 20647, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_227 :
    ltS40_boxOk 4 ⟨20647, 20903, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_228 :
    ltS40_boxOk 4 ⟨20903, 21159, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_229 :
    ltS40_boxOk 4 ⟨21159, 21415, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_230 :
    ltS40_boxOk 4 ⟨21415, 21671, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_231 :
    ltS40_boxOk 4 ⟨21671, 21927, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_232 :
    ltS40_boxOk 4 ⟨21927, 22183, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_233 :
    ltS40_boxOk 4 ⟨22183, 22439, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_234 :
    ltS40_boxOk 4 ⟨22439, 22695, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_235 :
    ltS40_boxOk 4 ⟨22695, 22951, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_236 :
    ltS40_boxOk 4 ⟨22951, 23207, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_237 :
    ltS40_boxOk 4 ⟨23207, 23463, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_238 :
    ltS40_boxOk 4 ⟨23463, 23719, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_239 :
    ltS40_boxOk 4 ⟨23719, 23975, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_240 :
    ltS40_boxOk 4 ⟨23975, 24231, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_241 :
    ltS40_boxOk 4 ⟨24231, 24487, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_242 :
    ltS40_boxOk 4 ⟨24487, 24743, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_243 :
    ltS40_boxOk 4 ⟨24743, 24999, 2048, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_244 :
    ltS40_boxOk 4 ⟨24999, 25511, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_245 :
    ltS40_boxOk 4 ⟨25511, 26023, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_246 :
    ltS40_boxOk 4 ⟨26023, 26535, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_247 :
    ltS40_boxOk 4 ⟨26535, 27047, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_248 :
    ltS40_boxOk 4 ⟨27047, 27559, 2048, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_249 :
    ltS40_boxOk 4 ⟨27559, 28071, 2048, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_250 :
    ltS40_boxOk 4 ⟨28071, 28583, 2048, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_251 :
    ltS40_boxOk 4 ⟨28583, 29095, 2048, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_252 :
    ltS40_boxOk 4 ⟨29095, 29607, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_253 :
    ltS40_boxOk 4 ⟨29607, 30119, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_254 :
    ltS40_boxOk 4 ⟨30119, 30631, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_255 :
    ltS40_boxOk 4 ⟨30631, 31143, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_256 :
    ltS40_boxOk 4 ⟨31143, 31655, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_257 :
    ltS40_boxOk 4 ⟨31655, 32167, 2048, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_258 :
    ltS40_boxOk 4 ⟨32167, 32679, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_259 :
    ltS40_boxOk 4 ⟨32679, 33703, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_260 :
    ltS40_boxOk 4 ⟨33703, 34727, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_261 :
    ltS40_boxOk 4 ⟨34727, 35751, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_262 :
    ltS40_boxOk 4 ⟨35751, 36775, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_263 :
    ltS40_boxOk 4 ⟨36775, 37799, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_264 :
    ltS40_boxOk 4 ⟨37799, 38823, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_265 :
    ltS40_boxOk 4 ⟨38823, 39847, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_266 :
    ltS40_boxOk 4 ⟨39847, 40871, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_267 :
    ltS40_boxOk 4 ⟨40871, 41895, 2048, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_268 :
    ltS40_boxOk 4 ⟨41895, 42919, 2048, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_269 :
    ltS40_boxOk 4 ⟨42919, 43943, 2048, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_270 :
    ltS40_boxOk 4 ⟨43943, 44967, 2048, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_271 :
    ltS40_boxOk 4 ⟨44967, 45991, 2048, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_272 :
    ltS40_boxOk 4 ⟨45991, 48039, 2048, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_273 :
    ltS40_boxOk 4 ⟨48039, 50087, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_274 :
    ltS40_boxOk 4 ⟨50087, 52135, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_275 :
    ltS40_boxOk 4 ⟨52135, 54183, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_276 :
    ltS40_boxOk 4 ⟨54183, 56231, 2048, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_277 :
    ltS40_boxOk 4 ⟨56231, 58279, 2048, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_278 :
    ltS40_boxOk 4 ⟨58279, 60327, 2048, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_279 :
    ltS40_boxOk 4 ⟨60327, 62375, 2048, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_280 :
    ltS40_boxOk 4 ⟨62375, 64423, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_281 :
    ltS40_boxOk 4 ⟨64423, 66471, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_282 :
    ltS40_boxOk 4 ⟨66471, 68519, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_283 :
    ltS40_boxOk 4 ⟨68519, 70567, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_284 :
    ltS40_boxOk 4 ⟨70567, 74663, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_285 :
    ltS40_boxOk 4 ⟨74663, 78759, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_286 :
    ltS40_boxOk 4 ⟨78759, 82855, 2048, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_287 :
    ltS40_boxOk 4 ⟨82855, 86951, 2048, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_288 :
    ltS40_boxOk 4 ⟨86951, 91047, 2048, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_289 :
    ltS40_boxOk 4 ⟨91047, 95143, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_290 :
    ltS40_boxOk 4 ⟨95143, 99239, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_291 :
    ltS40_boxOk 4 ⟨99239, 103335, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_292 :
    ltS40_boxOk 4 ⟨103335, 107431, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_293 :
    ltS40_boxOk 4 ⟨107431, 111527, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_294 :
    ltS40_boxOk 4 ⟨111527, 115623, 2048, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_295 :
    ltS40_boxOk 4 ⟨115623, 122880, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      4 60 1
      11879 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      4 60 1
      5 1 (ltS40_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_59 <|
  hr
private theorem ltS40_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      4 60 1
      13799 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      4 60 1
      11879 2048 (ltS40_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_119 <|
  hr
private theorem ltS40_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      4 60 1
      15975 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      4 60 1
      13799 2048 (ltS40_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_179 <|
  hr
private theorem ltS40_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      4 60 1
      23975 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      4 60 1
      15975 2048 (ltS40_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_239 <|
  hr
private theorem ltS40_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      4 60 1
      23975 2048 ltS40_sp4_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp4_295 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS40_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      4 60 1
      5 1 ltS40_sp4_boxes = true :=
  ltS40_sp4_ok_s0 <|
  ltS40_sp4_ok_s1 <|
  ltS40_sp4_ok_s2 <|
  ltS40_sp4_ok_s3 <|
  ltS40_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
