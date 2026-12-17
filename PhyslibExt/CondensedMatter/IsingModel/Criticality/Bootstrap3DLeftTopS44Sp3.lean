/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Core

/-!
# Single Spin Chunk 3 for `[0.51185, 0.51200] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS44` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS44_sp8_0 :
    ltS44_boxOk 8 ⟨9216, 9217, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_1 :
    ltS44_boxOk 8 ⟨9217, 9219, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_2 :
    ltS44_boxOk 8 ⟨9219, 9223, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_3 :
    ltS44_boxOk 8 ⟨9223, 9231, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_4 :
    ltS44_boxOk 8 ⟨9231, 9239, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_5 :
    ltS44_boxOk 8 ⟨9239, 9255, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_6 :
    ltS44_boxOk 8 ⟨9255, 9271, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_7 :
    ltS44_boxOk 8 ⟨9271, 9287, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_8 :
    ltS44_boxOk 8 ⟨9287, 9303, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_9 :
    ltS44_boxOk 8 ⟨9303, 9319, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_10 :
    ltS44_boxOk 8 ⟨9319, 9335, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_11 :
    ltS44_boxOk 8 ⟨9335, 9351, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_12 :
    ltS44_boxOk 8 ⟨9351, 9367, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_13 :
    ltS44_boxOk 8 ⟨9367, 9383, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_14 :
    ltS44_boxOk 8 ⟨9383, 9415, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_15 :
    ltS44_boxOk 8 ⟨9415, 9447, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_16 :
    ltS44_boxOk 8 ⟨9447, 9479, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_17 :
    ltS44_boxOk 8 ⟨9479, 9511, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_18 :
    ltS44_boxOk 8 ⟨9511, 9543, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_19 :
    ltS44_boxOk 8 ⟨9543, 9575, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_20 :
    ltS44_boxOk 8 ⟨9575, 9607, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_21 :
    ltS44_boxOk 8 ⟨9607, 9639, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_22 :
    ltS44_boxOk 8 ⟨9639, 9671, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_23 :
    ltS44_boxOk 8 ⟨9671, 9703, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_24 :
    ltS44_boxOk 8 ⟨9703, 9735, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_25 :
    ltS44_boxOk 8 ⟨9735, 9767, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_26 :
    ltS44_boxOk 8 ⟨9767, 9799, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_27 :
    ltS44_boxOk 8 ⟨9799, 9831, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_28 :
    ltS44_boxOk 8 ⟨9831, 9863, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_29 :
    ltS44_boxOk 8 ⟨9863, 9895, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_30 :
    ltS44_boxOk 8 ⟨9895, 9927, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_31 :
    ltS44_boxOk 8 ⟨9927, 9959, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_32 :
    ltS44_boxOk 8 ⟨9959, 9991, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_33 :
    ltS44_boxOk 8 ⟨9991, 10023, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_34 :
    ltS44_boxOk 8 ⟨10023, 10055, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_35 :
    ltS44_boxOk 8 ⟨10055, 10087, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_36 :
    ltS44_boxOk 8 ⟨10087, 10119, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_37 :
    ltS44_boxOk 8 ⟨10119, 10151, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_38 :
    ltS44_boxOk 8 ⟨10151, 10183, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_39 :
    ltS44_boxOk 8 ⟨10183, 10215, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_40 :
    ltS44_boxOk 8 ⟨10215, 10247, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_41 :
    ltS44_boxOk 8 ⟨10247, 10279, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_42 :
    ltS44_boxOk 8 ⟨10279, 10311, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_43 :
    ltS44_boxOk 8 ⟨10311, 10343, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_44 :
    ltS44_boxOk 8 ⟨10343, 10375, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_45 :
    ltS44_boxOk 8 ⟨10375, 10407, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_46 :
    ltS44_boxOk 8 ⟨10407, 10439, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_47 :
    ltS44_boxOk 8 ⟨10439, 10471, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_48 :
    ltS44_boxOk 8 ⟨10471, 10503, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_49 :
    ltS44_boxOk 8 ⟨10503, 10535, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_50 :
    ltS44_boxOk 8 ⟨10535, 10567, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_51 :
    ltS44_boxOk 8 ⟨10567, 10599, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_52 :
    ltS44_boxOk 8 ⟨10599, 10631, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_53 :
    ltS44_boxOk 8 ⟨10631, 10663, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_54 :
    ltS44_boxOk 8 ⟨10663, 10695, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_55 :
    ltS44_boxOk 8 ⟨10695, 10727, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_56 :
    ltS44_boxOk 8 ⟨10727, 10759, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_57 :
    ltS44_boxOk 8 ⟨10759, 10791, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_58 :
    ltS44_boxOk 8 ⟨10791, 10823, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_59 :
    ltS44_boxOk 8 ⟨10823, 10855, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_60 :
    ltS44_boxOk 8 ⟨10855, 10887, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_61 :
    ltS44_boxOk 8 ⟨10887, 10919, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_62 :
    ltS44_boxOk 8 ⟨10919, 10951, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_63 :
    ltS44_boxOk 8 ⟨10951, 10983, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_64 :
    ltS44_boxOk 8 ⟨10983, 11015, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_65 :
    ltS44_boxOk 8 ⟨11015, 11047, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_66 :
    ltS44_boxOk 8 ⟨11047, 11079, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_67 :
    ltS44_boxOk 8 ⟨11079, 11095, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_68 :
    ltS44_boxOk 8 ⟨11095, 11111, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_69 :
    ltS44_boxOk 8 ⟨11111, 11127, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_70 :
    ltS44_boxOk 8 ⟨11127, 11143, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_71 :
    ltS44_boxOk 8 ⟨11143, 11159, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_72 :
    ltS44_boxOk 8 ⟨11159, 11175, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_73 :
    ltS44_boxOk 8 ⟨11175, 11191, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_74 :
    ltS44_boxOk 8 ⟨11191, 11207, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_75 :
    ltS44_boxOk 8 ⟨11207, 11223, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_76 :
    ltS44_boxOk 8 ⟨11223, 11239, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_77 :
    ltS44_boxOk 8 ⟨11239, 11271, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_78 :
    ltS44_boxOk 8 ⟨11271, 11303, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_79 :
    ltS44_boxOk 8 ⟨11303, 11335, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_80 :
    ltS44_boxOk 8 ⟨11335, 11367, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_81 :
    ltS44_boxOk 8 ⟨11367, 11399, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_82 :
    ltS44_boxOk 8 ⟨11399, 11431, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_83 :
    ltS44_boxOk 8 ⟨11431, 11463, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_84 :
    ltS44_boxOk 8 ⟨11463, 11495, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_85 :
    ltS44_boxOk 8 ⟨11495, 11527, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_86 :
    ltS44_boxOk 8 ⟨11527, 11559, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_87 :
    ltS44_boxOk 8 ⟨11559, 11591, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_88 :
    ltS44_boxOk 8 ⟨11591, 11623, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_89 :
    ltS44_boxOk 8 ⟨11623, 11655, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_90 :
    ltS44_boxOk 8 ⟨11655, 11687, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_91 :
    ltS44_boxOk 8 ⟨11687, 11719, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_92 :
    ltS44_boxOk 8 ⟨11719, 11751, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_93 :
    ltS44_boxOk 8 ⟨11751, 11783, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_94 :
    ltS44_boxOk 8 ⟨11783, 11815, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_95 :
    ltS44_boxOk 8 ⟨11815, 11847, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_96 :
    ltS44_boxOk 8 ⟨11847, 11879, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_97 :
    ltS44_boxOk 8 ⟨11879, 11911, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_98 :
    ltS44_boxOk 8 ⟨11911, 11943, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_99 :
    ltS44_boxOk 8 ⟨11943, 12007, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_100 :
    ltS44_boxOk 8 ⟨12007, 12071, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_101 :
    ltS44_boxOk 8 ⟨12071, 12135, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_102 :
    ltS44_boxOk 8 ⟨12135, 12199, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_103 :
    ltS44_boxOk 8 ⟨12199, 12263, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_104 :
    ltS44_boxOk 8 ⟨12263, 12327, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_105 :
    ltS44_boxOk 8 ⟨12327, 12391, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_106 :
    ltS44_boxOk 8 ⟨12391, 12455, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_107 :
    ltS44_boxOk 8 ⟨12455, 12519, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_108 :
    ltS44_boxOk 8 ⟨12519, 12583, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_109 :
    ltS44_boxOk 8 ⟨12583, 12647, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_110 :
    ltS44_boxOk 8 ⟨12647, 12711, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_111 :
    ltS44_boxOk 8 ⟨12711, 12775, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_112 :
    ltS44_boxOk 8 ⟨12775, 12839, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_113 :
    ltS44_boxOk 8 ⟨12839, 12903, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_114 :
    ltS44_boxOk 8 ⟨12903, 12967, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_115 :
    ltS44_boxOk 8 ⟨12967, 13095, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_116 :
    ltS44_boxOk 8 ⟨13095, 13223, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_117 :
    ltS44_boxOk 8 ⟨13223, 13351, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_118 :
    ltS44_boxOk 8 ⟨13351, 13479, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_119 :
    ltS44_boxOk 8 ⟨13479, 13607, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_120 :
    ltS44_boxOk 8 ⟨13607, 13735, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_121 :
    ltS44_boxOk 8 ⟨13735, 13863, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_122 :
    ltS44_boxOk 8 ⟨13863, 13991, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_123 :
    ltS44_boxOk 8 ⟨13991, 14119, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_124 :
    ltS44_boxOk 8 ⟨14119, 14247, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_125 :
    ltS44_boxOk 8 ⟨14247, 14375, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_126 :
    ltS44_boxOk 8 ⟨14375, 14503, 1024, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_127 :
    ltS44_boxOk 8 ⟨14503, 14631, 1024, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_128 :
    ltS44_boxOk 8 ⟨14631, 14759, 1024, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_129 :
    ltS44_boxOk 8 ⟨14759, 14887, 1024, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_130 :
    ltS44_boxOk 8 ⟨14887, 15143, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_131 :
    ltS44_boxOk 8 ⟨15143, 15399, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_132 :
    ltS44_boxOk 8 ⟨15399, 15655, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_133 :
    ltS44_boxOk 8 ⟨15655, 15911, 1024, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_134 :
    ltS44_boxOk 8 ⟨15911, 16167, 1024, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_135 :
    ltS44_boxOk 8 ⟨16167, 16423, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_136 :
    ltS44_boxOk 8 ⟨16423, 16679, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_137 :
    ltS44_boxOk 8 ⟨16679, 16935, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_138 :
    ltS44_boxOk 8 ⟨16935, 17191, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_139 :
    ltS44_boxOk 8 ⟨17191, 17447, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_140 :
    ltS44_boxOk 8 ⟨17447, 17703, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_141 :
    ltS44_boxOk 8 ⟨17703, 17959, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_142 :
    ltS44_boxOk 8 ⟨17959, 18215, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_143 :
    ltS44_boxOk 8 ⟨18215, 18727, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_144 :
    ltS44_boxOk 8 ⟨18727, 19239, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_145 :
    ltS44_boxOk 8 ⟨19239, 19751, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_146 :
    ltS44_boxOk 8 ⟨19751, 20263, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_147 :
    ltS44_boxOk 8 ⟨20263, 20775, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_148 :
    ltS44_boxOk 8 ⟨20775, 21287, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_149 :
    ltS44_boxOk 8 ⟨21287, 21799, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_150 :
    ltS44_boxOk 8 ⟨21799, 22311, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_151 :
    ltS44_boxOk 8 ⟨22311, 22823, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_152 :
    ltS44_boxOk 8 ⟨22823, 23335, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_153 :
    ltS44_boxOk 8 ⟨23335, 23847, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_154 :
    ltS44_boxOk 8 ⟨23847, 24359, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_155 :
    ltS44_boxOk 8 ⟨24359, 25383, 1024, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_156 :
    ltS44_boxOk 8 ⟨25383, 26407, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_157 :
    ltS44_boxOk 8 ⟨26407, 27431, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_158 :
    ltS44_boxOk 8 ⟨27431, 28455, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_159 :
    ltS44_boxOk 8 ⟨28455, 29479, 1024, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_160 :
    ltS44_boxOk 8 ⟨29479, 30503, 1024, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_161 :
    ltS44_boxOk 8 ⟨30503, 31527, 1024, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_162 :
    ltS44_boxOk 8 ⟨31527, 32551, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_163 :
    ltS44_boxOk 8 ⟨32551, 33575, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_164 :
    ltS44_boxOk 8 ⟨33575, 34599, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_165 :
    ltS44_boxOk 8 ⟨34599, 35623, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_166 :
    ltS44_boxOk 8 ⟨35623, 37671, 1024, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_167 :
    ltS44_boxOk 8 ⟨37671, 39719, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_168 :
    ltS44_boxOk 8 ⟨39719, 41767, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_169 :
    ltS44_boxOk 8 ⟨41767, 43815, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_170 :
    ltS44_boxOk 8 ⟨43815, 45863, 1024, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_171 :
    ltS44_boxOk 8 ⟨45863, 47911, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_172 :
    ltS44_boxOk 8 ⟨47911, 49959, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_173 :
    ltS44_boxOk 8 ⟨49959, 52007, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_174 :
    ltS44_boxOk 8 ⟨52007, 54055, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_175 :
    ltS44_boxOk 8 ⟨54055, 56103, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_176 :
    ltS44_boxOk 8 ⟨56103, 58151, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_177 :
    ltS44_boxOk 8 ⟨58151, 61440, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      8 60 1
      10855 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      8 60 1
      9 1 (ltS44_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_59 <|
  hr
private theorem ltS44_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      8 60 1
      13607 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      8 60 1
      10855 1024 (ltS44_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_119 <|
  hr
private theorem ltS44_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      8 60 1
      13607 1024 ltS44_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp8_177 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS44_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      8 60 1
      9 1 ltS44_sp8_boxes = true :=
  ltS44_sp8_ok_s0 <|
  ltS44_sp8_ok_s1 <|
  ltS44_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
