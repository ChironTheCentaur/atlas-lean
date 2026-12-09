/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS26Core

/-!
# Single Spin Chunk 1 for `[0.505325, 0.505550] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS26` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS26_sp4_0 :
    ltS26_boxOk 4 ⟨2560, 2561, 512, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_1 :
    ltS26_boxOk 4 ⟨5122, 5123, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_2 :
    ltS26_boxOk 4 ⟨5123, 5124, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_3 :
    ltS26_boxOk 4 ⟨5124, 5125, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_4 :
    ltS26_boxOk 4 ⟨10250, 10251, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_5 :
    ltS26_boxOk 4 ⟨10251, 10252, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_6 :
    ltS26_boxOk 4 ⟨10252, 10253, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_7 :
    ltS26_boxOk 4 ⟨10253, 10254, 2048, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_8 :
    ltS26_boxOk 4 ⟨20508, 20509, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_9 :
    ltS26_boxOk 4 ⟨20509, 20510, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_10 :
    ltS26_boxOk 4 ⟨20510, 20511, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_11 :
    ltS26_boxOk 4 ⟨20511, 20512, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_12 :
    ltS26_boxOk 4 ⟨20512, 20513, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_13 :
    ltS26_boxOk 4 ⟨20513, 20515, 4096, 28, 12, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_14 :
    ltS26_boxOk 4 ⟨20515, 20517, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_15 :
    ltS26_boxOk 4 ⟨20517, 20519, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_16 :
    ltS26_boxOk 4 ⟨20519, 20523, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_17 :
    ltS26_boxOk 4 ⟨20523, 20527, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_18 :
    ltS26_boxOk 4 ⟨20527, 20531, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_19 :
    ltS26_boxOk 4 ⟨20531, 20535, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_20 :
    ltS26_boxOk 4 ⟨20535, 20543, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_21 :
    ltS26_boxOk 4 ⟨20543, 20551, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_22 :
    ltS26_boxOk 4 ⟨20551, 20559, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_23 :
    ltS26_boxOk 4 ⟨20559, 20567, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_24 :
    ltS26_boxOk 4 ⟨20567, 20575, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_25 :
    ltS26_boxOk 4 ⟨20575, 20591, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_26 :
    ltS26_boxOk 4 ⟨20591, 20607, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_27 :
    ltS26_boxOk 4 ⟨20607, 20623, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_28 :
    ltS26_boxOk 4 ⟨20623, 20639, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_29 :
    ltS26_boxOk 4 ⟨20639, 20655, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_30 :
    ltS26_boxOk 4 ⟨20655, 20671, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_31 :
    ltS26_boxOk 4 ⟨20671, 20687, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_32 :
    ltS26_boxOk 4 ⟨20687, 20703, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_33 :
    ltS26_boxOk 4 ⟨20703, 20735, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_34 :
    ltS26_boxOk 4 ⟨20735, 20767, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_35 :
    ltS26_boxOk 4 ⟨20767, 20799, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_36 :
    ltS26_boxOk 4 ⟨20799, 20831, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_37 :
    ltS26_boxOk 4 ⟨20831, 20863, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_38 :
    ltS26_boxOk 4 ⟨20863, 20895, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_39 :
    ltS26_boxOk 4 ⟨20895, 20927, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_40 :
    ltS26_boxOk 4 ⟨20927, 20959, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_41 :
    ltS26_boxOk 4 ⟨20959, 20991, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_42 :
    ltS26_boxOk 4 ⟨20991, 21023, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_43 :
    ltS26_boxOk 4 ⟨21023, 21055, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_44 :
    ltS26_boxOk 4 ⟨21055, 21087, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_45 :
    ltS26_boxOk 4 ⟨21087, 21151, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_46 :
    ltS26_boxOk 4 ⟨21151, 21215, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_47 :
    ltS26_boxOk 4 ⟨21215, 21279, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_48 :
    ltS26_boxOk 4 ⟨21279, 21343, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_49 :
    ltS26_boxOk 4 ⟨21343, 21407, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_50 :
    ltS26_boxOk 4 ⟨21407, 21471, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_51 :
    ltS26_boxOk 4 ⟨21471, 21535, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_52 :
    ltS26_boxOk 4 ⟨21535, 21599, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_53 :
    ltS26_boxOk 4 ⟨21599, 21663, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_54 :
    ltS26_boxOk 4 ⟨21663, 21727, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_55 :
    ltS26_boxOk 4 ⟨21727, 21791, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_56 :
    ltS26_boxOk 4 ⟨21791, 21855, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_57 :
    ltS26_boxOk 4 ⟨21855, 21919, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_58 :
    ltS26_boxOk 4 ⟨21919, 21983, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_59 :
    ltS26_boxOk 4 ⟨21983, 22047, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_60 :
    ltS26_boxOk 4 ⟨22047, 22111, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_61 :
    ltS26_boxOk 4 ⟨22111, 22175, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_62 :
    ltS26_boxOk 4 ⟨22175, 22239, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_63 :
    ltS26_boxOk 4 ⟨22239, 22303, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_64 :
    ltS26_boxOk 4 ⟨22303, 22367, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_65 :
    ltS26_boxOk 4 ⟨22367, 22431, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_66 :
    ltS26_boxOk 4 ⟨22431, 22495, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_67 :
    ltS26_boxOk 4 ⟨22495, 22559, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_68 :
    ltS26_boxOk 4 ⟨22559, 22623, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_69 :
    ltS26_boxOk 4 ⟨22623, 22687, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_70 :
    ltS26_boxOk 4 ⟨22687, 22815, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_71 :
    ltS26_boxOk 4 ⟨22815, 22943, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_72 :
    ltS26_boxOk 4 ⟨22943, 23071, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_73 :
    ltS26_boxOk 4 ⟨23071, 23199, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_74 :
    ltS26_boxOk 4 ⟨23199, 23327, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_75 :
    ltS26_boxOk 4 ⟨23327, 23455, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_76 :
    ltS26_boxOk 4 ⟨23455, 23583, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_77 :
    ltS26_boxOk 4 ⟨23583, 23711, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_78 :
    ltS26_boxOk 4 ⟨23711, 23839, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_79 :
    ltS26_boxOk 4 ⟨23839, 23967, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_80 :
    ltS26_boxOk 4 ⟨23967, 24095, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_81 :
    ltS26_boxOk 4 ⟨24095, 24223, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_82 :
    ltS26_boxOk 4 ⟨24223, 24351, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_83 :
    ltS26_boxOk 4 ⟨24351, 24479, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_84 :
    ltS26_boxOk 4 ⟨24479, 24607, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_85 :
    ltS26_boxOk 4 ⟨24607, 24735, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_86 :
    ltS26_boxOk 4 ⟨24735, 24863, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_87 :
    ltS26_boxOk 4 ⟨24863, 24991, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_88 :
    ltS26_boxOk 4 ⟨24991, 25119, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_89 :
    ltS26_boxOk 4 ⟨25119, 25247, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_90 :
    ltS26_boxOk 4 ⟨25247, 25375, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_91 :
    ltS26_boxOk 4 ⟨25375, 25503, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_92 :
    ltS26_boxOk 4 ⟨25503, 25631, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_93 :
    ltS26_boxOk 4 ⟨25631, 25759, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_94 :
    ltS26_boxOk 4 ⟨25759, 25887, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_95 :
    ltS26_boxOk 4 ⟨25887, 26015, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_96 :
    ltS26_boxOk 4 ⟨26015, 26143, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_97 :
    ltS26_boxOk 4 ⟨26143, 26271, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_98 :
    ltS26_boxOk 4 ⟨26271, 26399, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_99 :
    ltS26_boxOk 4 ⟨26399, 26527, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_100 :
    ltS26_boxOk 4 ⟨26527, 26591, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_101 :
    ltS26_boxOk 4 ⟨26591, 26655, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_102 :
    ltS26_boxOk 4 ⟨26655, 26719, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_103 :
    ltS26_boxOk 4 ⟨26719, 26783, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_104 :
    ltS26_boxOk 4 ⟨26783, 26847, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_105 :
    ltS26_boxOk 4 ⟨26847, 26911, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_106 :
    ltS26_boxOk 4 ⟨26911, 26975, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_107 :
    ltS26_boxOk 4 ⟨26975, 27039, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_108 :
    ltS26_boxOk 4 ⟨27039, 27103, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_109 :
    ltS26_boxOk 4 ⟨27103, 27167, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_110 :
    ltS26_boxOk 4 ⟨27167, 27231, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_111 :
    ltS26_boxOk 4 ⟨27231, 27295, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_112 :
    ltS26_boxOk 4 ⟨27295, 27359, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_113 :
    ltS26_boxOk 4 ⟨27359, 27423, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_114 :
    ltS26_boxOk 4 ⟨27423, 27487, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_115 :
    ltS26_boxOk 4 ⟨27487, 27551, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_116 :
    ltS26_boxOk 4 ⟨27551, 27615, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_117 :
    ltS26_boxOk 4 ⟨27615, 27679, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_118 :
    ltS26_boxOk 4 ⟨27679, 27743, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_119 :
    ltS26_boxOk 4 ⟨27743, 27807, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_120 :
    ltS26_boxOk 4 ⟨27807, 27871, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_121 :
    ltS26_boxOk 4 ⟨27871, 27935, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_122 :
    ltS26_boxOk 4 ⟨27935, 27999, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_123 :
    ltS26_boxOk 4 ⟨27999, 28063, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_124 :
    ltS26_boxOk 4 ⟨28063, 28127, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_125 :
    ltS26_boxOk 4 ⟨28127, 28191, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_126 :
    ltS26_boxOk 4 ⟨28191, 28255, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_127 :
    ltS26_boxOk 4 ⟨28255, 28319, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_128 :
    ltS26_boxOk 4 ⟨28319, 28383, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_129 :
    ltS26_boxOk 4 ⟨28383, 28447, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_130 :
    ltS26_boxOk 4 ⟨28447, 28511, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_131 :
    ltS26_boxOk 4 ⟨28511, 28575, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_132 :
    ltS26_boxOk 4 ⟨28575, 28639, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_133 :
    ltS26_boxOk 4 ⟨28639, 28703, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_134 :
    ltS26_boxOk 4 ⟨28703, 28767, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_135 :
    ltS26_boxOk 4 ⟨28767, 28831, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_136 :
    ltS26_boxOk 4 ⟨28831, 28895, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_137 :
    ltS26_boxOk 4 ⟨28895, 28959, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_138 :
    ltS26_boxOk 4 ⟨28959, 29023, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_139 :
    ltS26_boxOk 4 ⟨29023, 29087, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_140 :
    ltS26_boxOk 4 ⟨29087, 29119, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_141 :
    ltS26_boxOk 4 ⟨29119, 29151, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_142 :
    ltS26_boxOk 4 ⟨29151, 29183, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_143 :
    ltS26_boxOk 4 ⟨29183, 29215, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_144 :
    ltS26_boxOk 4 ⟨29215, 29247, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_145 :
    ltS26_boxOk 4 ⟨29247, 29279, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_146 :
    ltS26_boxOk 4 ⟨29279, 29311, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_147 :
    ltS26_boxOk 4 ⟨29311, 29343, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_148 :
    ltS26_boxOk 4 ⟨29343, 29375, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_149 :
    ltS26_boxOk 4 ⟨29375, 29407, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_150 :
    ltS26_boxOk 4 ⟨29407, 29439, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_151 :
    ltS26_boxOk 4 ⟨29439, 29471, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_152 :
    ltS26_boxOk 4 ⟨29471, 29503, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_153 :
    ltS26_boxOk 4 ⟨29503, 29535, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_154 :
    ltS26_boxOk 4 ⟨29535, 29567, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_155 :
    ltS26_boxOk 4 ⟨29567, 29599, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_156 :
    ltS26_boxOk 4 ⟨29599, 29631, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_157 :
    ltS26_boxOk 4 ⟨29631, 29663, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_158 :
    ltS26_boxOk 4 ⟨29663, 29695, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_159 :
    ltS26_boxOk 4 ⟨29695, 29727, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_160 :
    ltS26_boxOk 4 ⟨29727, 29759, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_161 :
    ltS26_boxOk 4 ⟨29759, 29791, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_162 :
    ltS26_boxOk 4 ⟨29791, 29823, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_163 :
    ltS26_boxOk 4 ⟨29823, 29855, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_164 :
    ltS26_boxOk 4 ⟨29855, 29887, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_165 :
    ltS26_boxOk 4 ⟨29887, 29919, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_166 :
    ltS26_boxOk 4 ⟨29919, 29951, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_167 :
    ltS26_boxOk 4 ⟨29951, 29967, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_168 :
    ltS26_boxOk 4 ⟨29967, 29983, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_169 :
    ltS26_boxOk 4 ⟨29983, 29999, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_170 :
    ltS26_boxOk 4 ⟨29999, 30015, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_171 :
    ltS26_boxOk 4 ⟨30015, 30031, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_172 :
    ltS26_boxOk 4 ⟨30031, 30047, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_173 :
    ltS26_boxOk 4 ⟨30047, 30063, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_174 :
    ltS26_boxOk 4 ⟨30063, 30079, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_175 :
    ltS26_boxOk 4 ⟨30079, 30095, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_176 :
    ltS26_boxOk 4 ⟨30095, 30111, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_177 :
    ltS26_boxOk 4 ⟨30111, 30127, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_178 :
    ltS26_boxOk 4 ⟨30127, 30143, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_179 :
    ltS26_boxOk 4 ⟨30143, 30159, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_180 :
    ltS26_boxOk 4 ⟨30159, 30175, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_181 :
    ltS26_boxOk 4 ⟨30175, 30191, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_182 :
    ltS26_boxOk 4 ⟨30191, 30207, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_183 :
    ltS26_boxOk 4 ⟨30207, 30223, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_184 :
    ltS26_boxOk 4 ⟨30223, 30239, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_185 :
    ltS26_boxOk 4 ⟨30239, 30255, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_186 :
    ltS26_boxOk 4 ⟨30255, 30271, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_187 :
    ltS26_boxOk 4 ⟨30271, 30287, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_188 :
    ltS26_boxOk 4 ⟨30287, 30303, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_189 :
    ltS26_boxOk 4 ⟨30303, 30319, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_190 :
    ltS26_boxOk 4 ⟨30319, 30335, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_191 :
    ltS26_boxOk 4 ⟨30335, 30351, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_192 :
    ltS26_boxOk 4 ⟨30351, 30367, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_193 :
    ltS26_boxOk 4 ⟨30367, 30383, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_194 :
    ltS26_boxOk 4 ⟨30383, 30399, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_195 :
    ltS26_boxOk 4 ⟨30399, 30415, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_196 :
    ltS26_boxOk 4 ⟨30415, 30431, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_197 :
    ltS26_boxOk 4 ⟨30431, 30447, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_198 :
    ltS26_boxOk 4 ⟨30447, 30463, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_199 :
    ltS26_boxOk 4 ⟨30463, 30479, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_200 :
    ltS26_boxOk 4 ⟨30479, 30495, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_201 :
    ltS26_boxOk 4 ⟨30495, 30511, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_202 :
    ltS26_boxOk 4 ⟨30511, 30527, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_203 :
    ltS26_boxOk 4 ⟨30527, 30543, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_204 :
    ltS26_boxOk 4 ⟨30543, 30559, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_205 :
    ltS26_boxOk 4 ⟨30559, 30575, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_206 :
    ltS26_boxOk 4 ⟨30575, 30591, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_207 :
    ltS26_boxOk 4 ⟨30591, 30607, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_208 :
    ltS26_boxOk 4 ⟨30607, 30623, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_209 :
    ltS26_boxOk 4 ⟨30623, 30639, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_210 :
    ltS26_boxOk 4 ⟨30639, 30655, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_211 :
    ltS26_boxOk 4 ⟨30655, 30671, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_212 :
    ltS26_boxOk 4 ⟨30671, 30687, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_213 :
    ltS26_boxOk 4 ⟨30687, 30703, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_214 :
    ltS26_boxOk 4 ⟨30703, 30735, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_215 :
    ltS26_boxOk 4 ⟨30735, 30767, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_216 :
    ltS26_boxOk 4 ⟨30767, 30799, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_217 :
    ltS26_boxOk 4 ⟨30799, 30831, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_218 :
    ltS26_boxOk 4 ⟨30831, 30863, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_219 :
    ltS26_boxOk 4 ⟨30863, 30895, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_220 :
    ltS26_boxOk 4 ⟨30895, 30927, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_221 :
    ltS26_boxOk 4 ⟨30927, 30959, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_222 :
    ltS26_boxOk 4 ⟨30959, 30991, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_223 :
    ltS26_boxOk 4 ⟨30991, 31023, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_224 :
    ltS26_boxOk 4 ⟨31023, 31055, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_225 :
    ltS26_boxOk 4 ⟨31055, 31087, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_226 :
    ltS26_boxOk 4 ⟨31087, 31119, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_227 :
    ltS26_boxOk 4 ⟨31119, 31151, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_228 :
    ltS26_boxOk 4 ⟨31151, 31183, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_229 :
    ltS26_boxOk 4 ⟨31183, 31215, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_230 :
    ltS26_boxOk 4 ⟨31215, 31247, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_231 :
    ltS26_boxOk 4 ⟨31247, 31279, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_232 :
    ltS26_boxOk 4 ⟨31279, 31311, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_233 :
    ltS26_boxOk 4 ⟨31311, 31343, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_234 :
    ltS26_boxOk 4 ⟨31343, 31375, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_235 :
    ltS26_boxOk 4 ⟨31375, 31407, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_236 :
    ltS26_boxOk 4 ⟨31407, 31439, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_237 :
    ltS26_boxOk 4 ⟨31439, 31471, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_238 :
    ltS26_boxOk 4 ⟨31471, 31503, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_239 :
    ltS26_boxOk 4 ⟨31503, 31535, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_240 :
    ltS26_boxOk 4 ⟨31535, 31567, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_241 :
    ltS26_boxOk 4 ⟨31567, 31599, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_242 :
    ltS26_boxOk 4 ⟨31599, 31663, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_243 :
    ltS26_boxOk 4 ⟨31663, 31727, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_244 :
    ltS26_boxOk 4 ⟨31727, 31791, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_245 :
    ltS26_boxOk 4 ⟨31791, 31855, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_246 :
    ltS26_boxOk 4 ⟨31855, 31919, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_247 :
    ltS26_boxOk 4 ⟨31919, 31983, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_248 :
    ltS26_boxOk 4 ⟨31983, 32047, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_249 :
    ltS26_boxOk 4 ⟨32047, 32111, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_250 :
    ltS26_boxOk 4 ⟨32111, 32175, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_251 :
    ltS26_boxOk 4 ⟨32175, 32239, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_252 :
    ltS26_boxOk 4 ⟨32239, 32303, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_253 :
    ltS26_boxOk 4 ⟨32303, 32367, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_254 :
    ltS26_boxOk 4 ⟨32367, 32431, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_255 :
    ltS26_boxOk 4 ⟨32431, 32495, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_256 :
    ltS26_boxOk 4 ⟨32495, 32559, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_257 :
    ltS26_boxOk 4 ⟨32559, 32623, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_258 :
    ltS26_boxOk 4 ⟨32623, 32687, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_259 :
    ltS26_boxOk 4 ⟨32687, 32751, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_260 :
    ltS26_boxOk 4 ⟨32751, 32815, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_261 :
    ltS26_boxOk 4 ⟨32815, 32879, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_262 :
    ltS26_boxOk 4 ⟨32879, 32943, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_263 :
    ltS26_boxOk 4 ⟨32943, 33007, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_264 :
    ltS26_boxOk 4 ⟨33007, 33071, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_265 :
    ltS26_boxOk 4 ⟨33071, 33135, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_266 :
    ltS26_boxOk 4 ⟨33135, 33199, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_267 :
    ltS26_boxOk 4 ⟨33199, 33263, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_268 :
    ltS26_boxOk 4 ⟨33263, 33327, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_269 :
    ltS26_boxOk 4 ⟨33327, 33391, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_270 :
    ltS26_boxOk 4 ⟨33391, 33455, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_271 :
    ltS26_boxOk 4 ⟨33455, 33519, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_272 :
    ltS26_boxOk 4 ⟨33519, 33583, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_273 :
    ltS26_boxOk 4 ⟨33583, 33647, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_274 :
    ltS26_boxOk 4 ⟨33647, 33711, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_275 :
    ltS26_boxOk 4 ⟨33711, 33775, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_276 :
    ltS26_boxOk 4 ⟨33775, 33839, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_277 :
    ltS26_boxOk 4 ⟨33839, 33903, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_278 :
    ltS26_boxOk 4 ⟨33903, 33967, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_279 :
    ltS26_boxOk 4 ⟨33967, 34031, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_280 :
    ltS26_boxOk 4 ⟨34031, 34095, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_281 :
    ltS26_boxOk 4 ⟨34095, 34159, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_282 :
    ltS26_boxOk 4 ⟨34159, 34223, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_283 :
    ltS26_boxOk 4 ⟨34223, 34287, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_284 :
    ltS26_boxOk 4 ⟨34287, 34351, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_285 :
    ltS26_boxOk 4 ⟨34351, 34415, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_286 :
    ltS26_boxOk 4 ⟨34415, 34479, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_287 :
    ltS26_boxOk 4 ⟨34479, 34607, 4096, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_288 :
    ltS26_boxOk 4 ⟨34607, 34735, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_289 :
    ltS26_boxOk 4 ⟨34735, 34863, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_290 :
    ltS26_boxOk 4 ⟨34863, 34991, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_291 :
    ltS26_boxOk 4 ⟨34991, 35119, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_292 :
    ltS26_boxOk 4 ⟨35119, 35247, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_293 :
    ltS26_boxOk 4 ⟨35247, 35375, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_294 :
    ltS26_boxOk 4 ⟨35375, 35503, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_295 :
    ltS26_boxOk 4 ⟨35503, 35631, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_296 :
    ltS26_boxOk 4 ⟨35631, 35759, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_297 :
    ltS26_boxOk 4 ⟨35759, 35887, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_298 :
    ltS26_boxOk 4 ⟨35887, 36015, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_299 :
    ltS26_boxOk 4 ⟨36015, 36143, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_300 :
    ltS26_boxOk 4 ⟨36143, 36271, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_301 :
    ltS26_boxOk 4 ⟨36271, 36399, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_302 :
    ltS26_boxOk 4 ⟨36399, 36527, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_303 :
    ltS26_boxOk 4 ⟨36527, 36655, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_304 :
    ltS26_boxOk 4 ⟨36655, 36783, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_305 :
    ltS26_boxOk 4 ⟨36783, 36911, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_306 :
    ltS26_boxOk 4 ⟨36911, 37039, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_307 :
    ltS26_boxOk 4 ⟨37039, 37167, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_308 :
    ltS26_boxOk 4 ⟨37167, 37295, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_309 :
    ltS26_boxOk 4 ⟨37295, 37423, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_310 :
    ltS26_boxOk 4 ⟨37423, 37551, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_311 :
    ltS26_boxOk 4 ⟨37551, 37679, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_312 :
    ltS26_boxOk 4 ⟨37679, 37807, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_313 :
    ltS26_boxOk 4 ⟨37807, 37935, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_314 :
    ltS26_boxOk 4 ⟨37935, 38063, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_315 :
    ltS26_boxOk 4 ⟨38063, 38191, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_316 :
    ltS26_boxOk 4 ⟨38191, 38319, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_317 :
    ltS26_boxOk 4 ⟨38319, 38447, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_318 :
    ltS26_boxOk 4 ⟨38447, 38575, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_319 :
    ltS26_boxOk 4 ⟨38575, 38703, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_320 :
    ltS26_boxOk 4 ⟨38703, 38831, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_321 :
    ltS26_boxOk 4 ⟨38831, 38959, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_322 :
    ltS26_boxOk 4 ⟨38959, 39087, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_323 :
    ltS26_boxOk 4 ⟨39087, 39215, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_324 :
    ltS26_boxOk 4 ⟨39215, 39343, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_325 :
    ltS26_boxOk 4 ⟨39343, 39471, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_326 :
    ltS26_boxOk 4 ⟨39471, 39599, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_327 :
    ltS26_boxOk 4 ⟨39599, 39727, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_328 :
    ltS26_boxOk 4 ⟨39727, 39855, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_329 :
    ltS26_boxOk 4 ⟨39855, 39983, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_330 :
    ltS26_boxOk 4 ⟨39983, 40111, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_331 :
    ltS26_boxOk 4 ⟨40111, 40239, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_332 :
    ltS26_boxOk 4 ⟨40239, 40367, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_333 :
    ltS26_boxOk 4 ⟨40367, 40495, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_334 :
    ltS26_boxOk 4 ⟨40495, 40623, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_335 :
    ltS26_boxOk 4 ⟨40623, 40751, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_336 :
    ltS26_boxOk 4 ⟨40751, 40879, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_337 :
    ltS26_boxOk 4 ⟨40879, 41007, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_338 :
    ltS26_boxOk 4 ⟨41007, 41135, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_339 :
    ltS26_boxOk 4 ⟨41135, 41263, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_340 :
    ltS26_boxOk 4 ⟨41263, 41391, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_341 :
    ltS26_boxOk 4 ⟨41391, 41519, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_342 :
    ltS26_boxOk 4 ⟨41519, 41647, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_343 :
    ltS26_boxOk 4 ⟨41647, 41775, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_344 :
    ltS26_boxOk 4 ⟨41775, 41903, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_345 :
    ltS26_boxOk 4 ⟨41903, 42031, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_346 :
    ltS26_boxOk 4 ⟨42031, 42159, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_347 :
    ltS26_boxOk 4 ⟨42159, 42287, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_348 :
    ltS26_boxOk 4 ⟨42287, 42415, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_349 :
    ltS26_boxOk 4 ⟨42415, 42543, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_350 :
    ltS26_boxOk 4 ⟨42543, 42671, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_351 :
    ltS26_boxOk 4 ⟨42671, 42799, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_352 :
    ltS26_boxOk 4 ⟨42799, 42927, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_353 :
    ltS26_boxOk 4 ⟨42927, 43055, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_354 :
    ltS26_boxOk 4 ⟨43055, 43183, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_355 :
    ltS26_boxOk 4 ⟨43183, 43311, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_356 :
    ltS26_boxOk 4 ⟨43311, 43439, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_357 :
    ltS26_boxOk 4 ⟨43439, 43567, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_358 :
    ltS26_boxOk 4 ⟨43567, 43695, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_359 :
    ltS26_boxOk 4 ⟨43695, 43823, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_360 :
    ltS26_boxOk 4 ⟨43823, 43951, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_361 :
    ltS26_boxOk 4 ⟨43951, 44079, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_362 :
    ltS26_boxOk 4 ⟨44079, 44207, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_363 :
    ltS26_boxOk 4 ⟨44207, 44335, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_364 :
    ltS26_boxOk 4 ⟨44335, 44463, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_365 :
    ltS26_boxOk 4 ⟨44463, 44591, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_366 :
    ltS26_boxOk 4 ⟨44591, 44719, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_367 :
    ltS26_boxOk 4 ⟨44719, 44847, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_368 :
    ltS26_boxOk 4 ⟨44847, 44975, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_369 :
    ltS26_boxOk 4 ⟨44975, 45103, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_370 :
    ltS26_boxOk 4 ⟨45103, 45231, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_371 :
    ltS26_boxOk 4 ⟨45231, 45359, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_372 :
    ltS26_boxOk 4 ⟨45359, 45487, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_373 :
    ltS26_boxOk 4 ⟨45487, 45615, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_374 :
    ltS26_boxOk 4 ⟨45615, 45743, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_375 :
    ltS26_boxOk 4 ⟨45743, 45871, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_376 :
    ltS26_boxOk 4 ⟨45871, 45999, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_377 :
    ltS26_boxOk 4 ⟨45999, 46127, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_378 :
    ltS26_boxOk 4 ⟨46127, 46255, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_379 :
    ltS26_boxOk 4 ⟨46255, 46383, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_380 :
    ltS26_boxOk 4 ⟨46383, 46511, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_381 :
    ltS26_boxOk 4 ⟨46511, 46639, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_382 :
    ltS26_boxOk 4 ⟨46639, 46767, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_383 :
    ltS26_boxOk 4 ⟨46767, 46895, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_384 :
    ltS26_boxOk 4 ⟨46895, 47023, 4096, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_385 :
    ltS26_boxOk 4 ⟨47023, 47151, 4096, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_386 :
    ltS26_boxOk 4 ⟨47151, 47279, 4096, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_387 :
    ltS26_boxOk 4 ⟨47279, 47535, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_388 :
    ltS26_boxOk 4 ⟨47535, 47791, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_389 :
    ltS26_boxOk 4 ⟨47791, 48047, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_390 :
    ltS26_boxOk 4 ⟨48047, 48303, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_391 :
    ltS26_boxOk 4 ⟨48303, 48559, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_392 :
    ltS26_boxOk 4 ⟨48559, 48815, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_393 :
    ltS26_boxOk 4 ⟨48815, 49071, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_394 :
    ltS26_boxOk 4 ⟨49071, 49327, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_395 :
    ltS26_boxOk 4 ⟨49327, 49583, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_396 :
    ltS26_boxOk 4 ⟨49583, 49839, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_397 :
    ltS26_boxOk 4 ⟨49839, 50095, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_398 :
    ltS26_boxOk 4 ⟨50095, 50351, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_399 :
    ltS26_boxOk 4 ⟨50351, 50607, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_400 :
    ltS26_boxOk 4 ⟨50607, 50863, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_401 :
    ltS26_boxOk 4 ⟨50863, 51119, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_402 :
    ltS26_boxOk 4 ⟨51119, 51375, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_403 :
    ltS26_boxOk 4 ⟨51375, 51631, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_404 :
    ltS26_boxOk 4 ⟨51631, 51887, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_405 :
    ltS26_boxOk 4 ⟨51887, 52143, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_406 :
    ltS26_boxOk 4 ⟨52143, 52399, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_407 :
    ltS26_boxOk 4 ⟨52399, 52655, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_408 :
    ltS26_boxOk 4 ⟨52655, 52911, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_409 :
    ltS26_boxOk 4 ⟨52911, 53167, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_410 :
    ltS26_boxOk 4 ⟨53167, 53423, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_411 :
    ltS26_boxOk 4 ⟨53423, 53679, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_412 :
    ltS26_boxOk 4 ⟨53679, 53935, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_413 :
    ltS26_boxOk 4 ⟨53935, 54191, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_414 :
    ltS26_boxOk 4 ⟨54191, 54447, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_415 :
    ltS26_boxOk 4 ⟨54447, 54703, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_416 :
    ltS26_boxOk 4 ⟨54703, 54959, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_417 :
    ltS26_boxOk 4 ⟨54959, 55471, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_418 :
    ltS26_boxOk 4 ⟨55471, 55983, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_419 :
    ltS26_boxOk 4 ⟨55983, 56495, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_420 :
    ltS26_boxOk 4 ⟨56495, 57007, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_421 :
    ltS26_boxOk 4 ⟨57007, 57519, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_422 :
    ltS26_boxOk 4 ⟨57519, 58031, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_423 :
    ltS26_boxOk 4 ⟨58031, 58543, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_424 :
    ltS26_boxOk 4 ⟨58543, 59055, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_425 :
    ltS26_boxOk 4 ⟨59055, 59567, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_426 :
    ltS26_boxOk 4 ⟨59567, 60079, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_427 :
    ltS26_boxOk 4 ⟨60079, 60591, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_428 :
    ltS26_boxOk 4 ⟨60591, 61103, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_429 :
    ltS26_boxOk 4 ⟨61103, 61615, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_430 :
    ltS26_boxOk 4 ⟨61615, 62127, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_431 :
    ltS26_boxOk 4 ⟨62127, 62639, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_432 :
    ltS26_boxOk 4 ⟨62639, 63151, 4096, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_433 :
    ltS26_boxOk 4 ⟨63151, 63663, 4096, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_434 :
    ltS26_boxOk 4 ⟨63663, 64175, 4096, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_435 :
    ltS26_boxOk 4 ⟨64175, 64687, 4096, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_436 :
    ltS26_boxOk 4 ⟨64687, 65199, 4096, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_437 :
    ltS26_boxOk 4 ⟨65199, 65711, 4096, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_438 :
    ltS26_boxOk 4 ⟨65711, 66223, 4096, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_439 :
    ltS26_boxOk 4 ⟨66223, 66735, 4096, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_440 :
    ltS26_boxOk 4 ⟨66735, 67247, 4096, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_441 :
    ltS26_boxOk 4 ⟨67247, 67759, 4096, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_442 :
    ltS26_boxOk 4 ⟨67759, 68783, 4096, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_443 :
    ltS26_boxOk 4 ⟨68783, 69807, 4096, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_444 :
    ltS26_boxOk 4 ⟨69807, 70831, 4096, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_445 :
    ltS26_boxOk 4 ⟨70831, 71855, 4096, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_446 :
    ltS26_boxOk 4 ⟨71855, 72879, 4096, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_447 :
    ltS26_boxOk 4 ⟨72879, 73903, 4096, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_448 :
    ltS26_boxOk 4 ⟨73903, 74927, 4096, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_449 :
    ltS26_boxOk 4 ⟨74927, 75951, 4096, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_450 :
    ltS26_boxOk 4 ⟨75951, 76975, 4096, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_451 :
    ltS26_boxOk 4 ⟨76975, 77999, 4096, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_452 :
    ltS26_boxOk 4 ⟨77999, 79023, 4096, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_453 :
    ltS26_boxOk 4 ⟨79023, 80047, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_454 :
    ltS26_boxOk 4 ⟨80047, 81071, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_455 :
    ltS26_boxOk 4 ⟨81071, 82095, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_456 :
    ltS26_boxOk 4 ⟨82095, 83119, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_457 :
    ltS26_boxOk 4 ⟨83119, 84143, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_458 :
    ltS26_boxOk 4 ⟨84143, 85167, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_459 :
    ltS26_boxOk 4 ⟨85167, 86191, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_460 :
    ltS26_boxOk 4 ⟨86191, 87215, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_461 :
    ltS26_boxOk 4 ⟨87215, 88239, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_462 :
    ltS26_boxOk 4 ⟨88239, 89263, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_463 :
    ltS26_boxOk 4 ⟨89263, 90287, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_464 :
    ltS26_boxOk 4 ⟨90287, 92335, 4096, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_465 :
    ltS26_boxOk 4 ⟨92335, 94383, 4096, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_466 :
    ltS26_boxOk 4 ⟨94383, 96431, 4096, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_467 :
    ltS26_boxOk 4 ⟨96431, 98479, 4096, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_468 :
    ltS26_boxOk 4 ⟨98479, 100527, 4096, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_469 :
    ltS26_boxOk 4 ⟨100527, 102575, 4096, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_470 :
    ltS26_boxOk 4 ⟨102575, 104623, 4096, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_471 :
    ltS26_boxOk 4 ⟨104623, 106671, 4096, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_472 :
    ltS26_boxOk 4 ⟨106671, 108719, 4096, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_473 :
    ltS26_boxOk 4 ⟨108719, 110767, 4096, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_474 :
    ltS26_boxOk 4 ⟨110767, 112815, 4096, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_475 :
    ltS26_boxOk 4 ⟨112815, 114863, 4096, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_476 :
    ltS26_boxOk 4 ⟨114863, 116911, 4096, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_477 :
    ltS26_boxOk 4 ⟨116911, 118959, 4096, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_478 :
    ltS26_boxOk 4 ⟨118959, 121007, 4096, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_479 :
    ltS26_boxOk 4 ⟨121007, 123055, 4096, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_480 :
    ltS26_boxOk 4 ⟨123055, 125103, 4096, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_481 :
    ltS26_boxOk 4 ⟨125103, 127151, 4096, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_482 :
    ltS26_boxOk 4 ⟨127151, 129199, 4096, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_483 :
    ltS26_boxOk 4 ⟨129199, 131247, 4096, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_484 :
    ltS26_boxOk 4 ⟨131247, 133295, 4096, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_485 :
    ltS26_boxOk 4 ⟨133295, 135343, 4096, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_486 :
    ltS26_boxOk 4 ⟨135343, 139439, 4096, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_487 :
    ltS26_boxOk 4 ⟨139439, 143535, 4096, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_488 :
    ltS26_boxOk 4 ⟨143535, 147631, 4096, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_489 :
    ltS26_boxOk 4 ⟨147631, 151727, 4096, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_490 :
    ltS26_boxOk 4 ⟨151727, 155823, 4096, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_491 :
    ltS26_boxOk 4 ⟨155823, 159919, 4096, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_492 :
    ltS26_boxOk 4 ⟨159919, 164015, 4096, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_493 :
    ltS26_boxOk 4 ⟨164015, 168111, 4096, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_494 :
    ltS26_boxOk 4 ⟨168111, 172207, 4096, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_495 :
    ltS26_boxOk 4 ⟨172207, 176303, 4096, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_496 :
    ltS26_boxOk 4 ⟨176303, 180399, 4096, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_497 :
    ltS26_boxOk 4 ⟨180399, 184495, 4096, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_498 :
    ltS26_boxOk 4 ⟨184495, 188591, 4096, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_499 :
    ltS26_boxOk 4 ⟨188591, 192687, 4096, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_500 :
    ltS26_boxOk 4 ⟨192687, 196783, 4096, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_501 :
    ltS26_boxOk 4 ⟨196783, 200879, 4096, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_502 :
    ltS26_boxOk 4 ⟨200879, 204975, 4096, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_503 :
    ltS26_boxOk 4 ⟨204975, 209071, 4096, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_504 :
    ltS26_boxOk 4 ⟨209071, 213167, 4096, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_505 :
    ltS26_boxOk 4 ⟨213167, 217263, 4096, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_506 :
    ltS26_boxOk 4 ⟨217263, 221359, 4096, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_507 :
    ltS26_boxOk 4 ⟨221359, 229551, 4096, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_508 :
    ltS26_boxOk 4 ⟨459102, 475311, 8192, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_509 :
    ltS26_boxOk 4 ⟨475311, 491520, 8192, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      22047 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      5 1 (ltS26_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_59 <|
  hr
private theorem ltS26_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      27807 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      22047 4096 (ltS26_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_119 <|
  hr
private theorem ltS26_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      30159 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      27807 4096 (ltS26_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_179 <|
  hr
private theorem ltS26_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      31535 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      30159 4096 (ltS26_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_239 <|
  hr
private theorem ltS26_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      36143 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      31535 4096 (ltS26_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_299 <|
  hr
private theorem ltS26_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      43823 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      36143 4096 (ltS26_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_359 <|
  hr
private theorem ltS26_sp4_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      56495 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      43823 4096 (ltS26_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_419 <|
  hr
private theorem ltS26_sp4_ok_s7 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      123055 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      56495 4096 (ltS26_sp4_boxes_c7 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_472 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_473 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_474 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_475 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_476 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_477 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_478 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_479 <|
  hr
private theorem ltS26_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      123055 4096 ltS26_sp4_boxes_c8 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_480 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_481 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_482 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_483 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_484 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_485 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_486 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_487 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_488 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_489 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_490 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_491 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_492 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_493 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_494 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_495 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_496 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_497 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_498 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_499 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_500 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_501 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_502 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_503 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_504 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_505 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_506 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_507 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_508 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp4_509 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS26_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      4 60 1
      5 1 ltS26_sp4_boxes = true :=
  ltS26_sp4_ok_s0 <|
  ltS26_sp4_ok_s1 <|
  ltS26_sp4_ok_s2 <|
  ltS26_sp4_ok_s3 <|
  ltS26_sp4_ok_s4 <|
  ltS26_sp4_ok_s5 <|
  ltS26_sp4_ok_s6 <|
  ltS26_sp4_ok_s7 <|
  ltS26_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
