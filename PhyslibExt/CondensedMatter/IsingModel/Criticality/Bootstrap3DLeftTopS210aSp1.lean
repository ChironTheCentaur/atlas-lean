/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210aCore

/-!
# Single Spin Chunk 1 for `[0.505940, 0.505980] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS210a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210a_sp4_0 :
    ltS210a_boxOk 4 ⟨5120, 5121, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_1 :
    ltS210a_boxOk 4 ⟨5121, 5122, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_2 :
    ltS210a_boxOk 4 ⟨5122, 5123, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_3 :
    ltS210a_boxOk 4 ⟨5123, 5124, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_4 :
    ltS210a_boxOk 4 ⟨5124, 5125, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_5 :
    ltS210a_boxOk 4 ⟨10250, 10251, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_6 :
    ltS210a_boxOk 4 ⟨10251, 10252, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_7 :
    ltS210a_boxOk 4 ⟨10252, 10253, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_8 :
    ltS210a_boxOk 4 ⟨20506, 20507, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_9 :
    ltS210a_boxOk 4 ⟨20507, 20508, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_10 :
    ltS210a_boxOk 4 ⟨20508, 20509, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_11 :
    ltS210a_boxOk 4 ⟨20509, 20510, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_12 :
    ltS210a_boxOk 4 ⟨20510, 20511, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_13 :
    ltS210a_boxOk 4 ⟨20511, 20512, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_14 :
    ltS210a_boxOk 4 ⟨20512, 20513, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_15 :
    ltS210a_boxOk 4 ⟨20513, 20515, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_16 :
    ltS210a_boxOk 4 ⟨20515, 20517, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_17 :
    ltS210a_boxOk 4 ⟨20517, 20519, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_18 :
    ltS210a_boxOk 4 ⟨20519, 20523, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_19 :
    ltS210a_boxOk 4 ⟨20523, 20527, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_20 :
    ltS210a_boxOk 4 ⟨20527, 20531, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_21 :
    ltS210a_boxOk 4 ⟨20531, 20535, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_22 :
    ltS210a_boxOk 4 ⟨20535, 20543, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_23 :
    ltS210a_boxOk 4 ⟨20543, 20551, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_24 :
    ltS210a_boxOk 4 ⟨20551, 20559, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_25 :
    ltS210a_boxOk 4 ⟨20559, 20567, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_26 :
    ltS210a_boxOk 4 ⟨20567, 20575, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_27 :
    ltS210a_boxOk 4 ⟨20575, 20591, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_28 :
    ltS210a_boxOk 4 ⟨20591, 20607, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_29 :
    ltS210a_boxOk 4 ⟨20607, 20623, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_30 :
    ltS210a_boxOk 4 ⟨20623, 20639, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_31 :
    ltS210a_boxOk 4 ⟨20639, 20655, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_32 :
    ltS210a_boxOk 4 ⟨20655, 20671, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_33 :
    ltS210a_boxOk 4 ⟨20671, 20687, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_34 :
    ltS210a_boxOk 4 ⟨20687, 20703, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_35 :
    ltS210a_boxOk 4 ⟨20703, 20735, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_36 :
    ltS210a_boxOk 4 ⟨20735, 20767, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_37 :
    ltS210a_boxOk 4 ⟨20767, 20799, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_38 :
    ltS210a_boxOk 4 ⟨20799, 20831, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_39 :
    ltS210a_boxOk 4 ⟨20831, 20863, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_40 :
    ltS210a_boxOk 4 ⟨20863, 20895, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_41 :
    ltS210a_boxOk 4 ⟨20895, 20927, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_42 :
    ltS210a_boxOk 4 ⟨20927, 20959, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_43 :
    ltS210a_boxOk 4 ⟨20959, 20991, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_44 :
    ltS210a_boxOk 4 ⟨20991, 21023, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_45 :
    ltS210a_boxOk 4 ⟨21023, 21055, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_46 :
    ltS210a_boxOk 4 ⟨21055, 21087, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_47 :
    ltS210a_boxOk 4 ⟨21087, 21151, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_48 :
    ltS210a_boxOk 4 ⟨21151, 21215, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_49 :
    ltS210a_boxOk 4 ⟨21215, 21279, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_50 :
    ltS210a_boxOk 4 ⟨21279, 21343, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_51 :
    ltS210a_boxOk 4 ⟨21343, 21407, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_52 :
    ltS210a_boxOk 4 ⟨21407, 21471, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_53 :
    ltS210a_boxOk 4 ⟨21471, 21535, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_54 :
    ltS210a_boxOk 4 ⟨21535, 21599, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_55 :
    ltS210a_boxOk 4 ⟨21599, 21663, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_56 :
    ltS210a_boxOk 4 ⟨21663, 21727, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_57 :
    ltS210a_boxOk 4 ⟨21727, 21791, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_58 :
    ltS210a_boxOk 4 ⟨21791, 21855, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_59 :
    ltS210a_boxOk 4 ⟨21855, 21919, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_60 :
    ltS210a_boxOk 4 ⟨21919, 21983, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_61 :
    ltS210a_boxOk 4 ⟨21983, 22047, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_62 :
    ltS210a_boxOk 4 ⟨22047, 22111, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_63 :
    ltS210a_boxOk 4 ⟨22111, 22175, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_64 :
    ltS210a_boxOk 4 ⟨22175, 22239, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_65 :
    ltS210a_boxOk 4 ⟨22239, 22303, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_66 :
    ltS210a_boxOk 4 ⟨22303, 22367, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_67 :
    ltS210a_boxOk 4 ⟨22367, 22431, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_68 :
    ltS210a_boxOk 4 ⟨22431, 22495, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_69 :
    ltS210a_boxOk 4 ⟨22495, 22559, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_70 :
    ltS210a_boxOk 4 ⟨22559, 22623, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_71 :
    ltS210a_boxOk 4 ⟨22623, 22687, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_72 :
    ltS210a_boxOk 4 ⟨22687, 22815, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_73 :
    ltS210a_boxOk 4 ⟨22815, 22943, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_74 :
    ltS210a_boxOk 4 ⟨22943, 23071, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_75 :
    ltS210a_boxOk 4 ⟨23071, 23199, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_76 :
    ltS210a_boxOk 4 ⟨23199, 23327, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_77 :
    ltS210a_boxOk 4 ⟨23327, 23455, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_78 :
    ltS210a_boxOk 4 ⟨23455, 23583, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_79 :
    ltS210a_boxOk 4 ⟨23583, 23711, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_80 :
    ltS210a_boxOk 4 ⟨23711, 23839, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_81 :
    ltS210a_boxOk 4 ⟨23839, 23967, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_82 :
    ltS210a_boxOk 4 ⟨23967, 24095, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_83 :
    ltS210a_boxOk 4 ⟨24095, 24223, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_84 :
    ltS210a_boxOk 4 ⟨24223, 24351, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_85 :
    ltS210a_boxOk 4 ⟨24351, 24479, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_86 :
    ltS210a_boxOk 4 ⟨24479, 24607, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_87 :
    ltS210a_boxOk 4 ⟨24607, 24735, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_88 :
    ltS210a_boxOk 4 ⟨24735, 24863, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_89 :
    ltS210a_boxOk 4 ⟨24863, 24991, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_90 :
    ltS210a_boxOk 4 ⟨24991, 25119, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_91 :
    ltS210a_boxOk 4 ⟨25119, 25247, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_92 :
    ltS210a_boxOk 4 ⟨25247, 25375, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_93 :
    ltS210a_boxOk 4 ⟨25375, 25503, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_94 :
    ltS210a_boxOk 4 ⟨25503, 25631, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_95 :
    ltS210a_boxOk 4 ⟨25631, 25759, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_96 :
    ltS210a_boxOk 4 ⟨25759, 25887, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_97 :
    ltS210a_boxOk 4 ⟨25887, 26015, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_98 :
    ltS210a_boxOk 4 ⟨26015, 26143, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_99 :
    ltS210a_boxOk 4 ⟨26143, 26271, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_100 :
    ltS210a_boxOk 4 ⟨26271, 26399, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_101 :
    ltS210a_boxOk 4 ⟨26399, 26463, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_102 :
    ltS210a_boxOk 4 ⟨26463, 26527, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_103 :
    ltS210a_boxOk 4 ⟨26527, 26591, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_104 :
    ltS210a_boxOk 4 ⟨26591, 26655, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_105 :
    ltS210a_boxOk 4 ⟨26655, 26719, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_106 :
    ltS210a_boxOk 4 ⟨26719, 26783, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_107 :
    ltS210a_boxOk 4 ⟨26783, 26847, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_108 :
    ltS210a_boxOk 4 ⟨26847, 26911, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_109 :
    ltS210a_boxOk 4 ⟨26911, 26975, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_110 :
    ltS210a_boxOk 4 ⟨26975, 27039, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_111 :
    ltS210a_boxOk 4 ⟨27039, 27103, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_112 :
    ltS210a_boxOk 4 ⟨27103, 27167, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_113 :
    ltS210a_boxOk 4 ⟨27167, 27231, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_114 :
    ltS210a_boxOk 4 ⟨27231, 27295, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_115 :
    ltS210a_boxOk 4 ⟨27295, 27359, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_116 :
    ltS210a_boxOk 4 ⟨27359, 27423, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_117 :
    ltS210a_boxOk 4 ⟨27423, 27487, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_118 :
    ltS210a_boxOk 4 ⟨27487, 27551, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_119 :
    ltS210a_boxOk 4 ⟨27551, 27615, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_120 :
    ltS210a_boxOk 4 ⟨27615, 27679, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_121 :
    ltS210a_boxOk 4 ⟨27679, 27743, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_122 :
    ltS210a_boxOk 4 ⟨27743, 27807, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_123 :
    ltS210a_boxOk 4 ⟨27807, 27871, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_124 :
    ltS210a_boxOk 4 ⟨27871, 27935, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_125 :
    ltS210a_boxOk 4 ⟨27935, 27999, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_126 :
    ltS210a_boxOk 4 ⟨27999, 28063, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_127 :
    ltS210a_boxOk 4 ⟨28063, 28127, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_128 :
    ltS210a_boxOk 4 ⟨28127, 28191, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_129 :
    ltS210a_boxOk 4 ⟨28191, 28255, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_130 :
    ltS210a_boxOk 4 ⟨28255, 28319, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_131 :
    ltS210a_boxOk 4 ⟨28319, 28383, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_132 :
    ltS210a_boxOk 4 ⟨28383, 28447, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_133 :
    ltS210a_boxOk 4 ⟨28447, 28511, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_134 :
    ltS210a_boxOk 4 ⟨28511, 28575, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_135 :
    ltS210a_boxOk 4 ⟨28575, 28639, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_136 :
    ltS210a_boxOk 4 ⟨28639, 28703, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_137 :
    ltS210a_boxOk 4 ⟨28703, 28767, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_138 :
    ltS210a_boxOk 4 ⟨28767, 28831, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_139 :
    ltS210a_boxOk 4 ⟨28831, 28895, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_140 :
    ltS210a_boxOk 4 ⟨28895, 28959, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_141 :
    ltS210a_boxOk 4 ⟨28959, 29023, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_142 :
    ltS210a_boxOk 4 ⟨29023, 29087, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_143 :
    ltS210a_boxOk 4 ⟨29087, 29119, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_144 :
    ltS210a_boxOk 4 ⟨29119, 29151, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_145 :
    ltS210a_boxOk 4 ⟨29151, 29183, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_146 :
    ltS210a_boxOk 4 ⟨29183, 29215, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_147 :
    ltS210a_boxOk 4 ⟨29215, 29247, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_148 :
    ltS210a_boxOk 4 ⟨29247, 29279, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_149 :
    ltS210a_boxOk 4 ⟨29279, 29311, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_150 :
    ltS210a_boxOk 4 ⟨29311, 29343, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_151 :
    ltS210a_boxOk 4 ⟨29343, 29375, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_152 :
    ltS210a_boxOk 4 ⟨29375, 29407, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_153 :
    ltS210a_boxOk 4 ⟨29407, 29439, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_154 :
    ltS210a_boxOk 4 ⟨29439, 29471, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_155 :
    ltS210a_boxOk 4 ⟨29471, 29503, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_156 :
    ltS210a_boxOk 4 ⟨29503, 29535, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_157 :
    ltS210a_boxOk 4 ⟨29535, 29567, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_158 :
    ltS210a_boxOk 4 ⟨29567, 29599, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_159 :
    ltS210a_boxOk 4 ⟨29599, 29631, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_160 :
    ltS210a_boxOk 4 ⟨29631, 29663, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_161 :
    ltS210a_boxOk 4 ⟨29663, 29695, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_162 :
    ltS210a_boxOk 4 ⟨29695, 29727, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_163 :
    ltS210a_boxOk 4 ⟨29727, 29759, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_164 :
    ltS210a_boxOk 4 ⟨29759, 29791, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_165 :
    ltS210a_boxOk 4 ⟨29791, 29823, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_166 :
    ltS210a_boxOk 4 ⟨29823, 29855, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_167 :
    ltS210a_boxOk 4 ⟨29855, 29887, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_168 :
    ltS210a_boxOk 4 ⟨29887, 29903, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_169 :
    ltS210a_boxOk 4 ⟨29903, 29919, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_170 :
    ltS210a_boxOk 4 ⟨29919, 29935, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_171 :
    ltS210a_boxOk 4 ⟨29935, 29951, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_172 :
    ltS210a_boxOk 4 ⟨29951, 29967, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_173 :
    ltS210a_boxOk 4 ⟨29967, 29983, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_174 :
    ltS210a_boxOk 4 ⟨29983, 29999, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_175 :
    ltS210a_boxOk 4 ⟨29999, 30015, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_176 :
    ltS210a_boxOk 4 ⟨30015, 30031, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_177 :
    ltS210a_boxOk 4 ⟨30031, 30047, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_178 :
    ltS210a_boxOk 4 ⟨30047, 30063, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_179 :
    ltS210a_boxOk 4 ⟨30063, 30079, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_180 :
    ltS210a_boxOk 4 ⟨30079, 30095, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_181 :
    ltS210a_boxOk 4 ⟨30095, 30111, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_182 :
    ltS210a_boxOk 4 ⟨30111, 30127, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_183 :
    ltS210a_boxOk 4 ⟨30127, 30143, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_184 :
    ltS210a_boxOk 4 ⟨30143, 30159, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_185 :
    ltS210a_boxOk 4 ⟨30159, 30175, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_186 :
    ltS210a_boxOk 4 ⟨30175, 30191, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_187 :
    ltS210a_boxOk 4 ⟨30191, 30199, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_188 :
    ltS210a_boxOk 4 ⟨30199, 30207, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_189 :
    ltS210a_boxOk 4 ⟨30207, 30215, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_190 :
    ltS210a_boxOk 4 ⟨30215, 30223, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_191 :
    ltS210a_boxOk 4 ⟨30223, 30231, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_192 :
    ltS210a_boxOk 4 ⟨30231, 30239, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_193 :
    ltS210a_boxOk 4 ⟨30239, 30247, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_194 :
    ltS210a_boxOk 4 ⟨30247, 30255, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_195 :
    ltS210a_boxOk 4 ⟨30255, 30263, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_196 :
    ltS210a_boxOk 4 ⟨30263, 30271, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_197 :
    ltS210a_boxOk 4 ⟨30271, 30279, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_198 :
    ltS210a_boxOk 4 ⟨30279, 30287, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_199 :
    ltS210a_boxOk 4 ⟨30287, 30295, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_200 :
    ltS210a_boxOk 4 ⟨30295, 30303, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_201 :
    ltS210a_boxOk 4 ⟨30303, 30311, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_202 :
    ltS210a_boxOk 4 ⟨30311, 30319, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_203 :
    ltS210a_boxOk 4 ⟨30319, 30327, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_204 :
    ltS210a_boxOk 4 ⟨30327, 30335, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_205 :
    ltS210a_boxOk 4 ⟨30335, 30343, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_206 :
    ltS210a_boxOk 4 ⟨30343, 30351, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_207 :
    ltS210a_boxOk 4 ⟨30351, 30359, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_208 :
    ltS210a_boxOk 4 ⟨30359, 30367, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_209 :
    ltS210a_boxOk 4 ⟨30367, 30375, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_210 :
    ltS210a_boxOk 4 ⟨30375, 30383, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_211 :
    ltS210a_boxOk 4 ⟨30383, 30391, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_212 :
    ltS210a_boxOk 4 ⟨30391, 30399, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_213 :
    ltS210a_boxOk 4 ⟨30399, 30407, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_214 :
    ltS210a_boxOk 4 ⟨30407, 30415, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_215 :
    ltS210a_boxOk 4 ⟨30415, 30423, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_216 :
    ltS210a_boxOk 4 ⟨30423, 30431, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_217 :
    ltS210a_boxOk 4 ⟨30431, 30439, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_218 :
    ltS210a_boxOk 4 ⟨30439, 30447, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_219 :
    ltS210a_boxOk 4 ⟨30447, 30455, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_220 :
    ltS210a_boxOk 4 ⟨30455, 30463, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_221 :
    ltS210a_boxOk 4 ⟨30463, 30479, 4096, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_222 :
    ltS210a_boxOk 4 ⟨30479, 30495, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_223 :
    ltS210a_boxOk 4 ⟨30495, 30511, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_224 :
    ltS210a_boxOk 4 ⟨30511, 30527, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_225 :
    ltS210a_boxOk 4 ⟨30527, 30543, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_226 :
    ltS210a_boxOk 4 ⟨30543, 30559, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_227 :
    ltS210a_boxOk 4 ⟨30559, 30575, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_228 :
    ltS210a_boxOk 4 ⟨30575, 30591, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_229 :
    ltS210a_boxOk 4 ⟨30591, 30607, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_230 :
    ltS210a_boxOk 4 ⟨30607, 30623, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_231 :
    ltS210a_boxOk 4 ⟨30623, 30639, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_232 :
    ltS210a_boxOk 4 ⟨30639, 30655, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_233 :
    ltS210a_boxOk 4 ⟨30655, 30671, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_234 :
    ltS210a_boxOk 4 ⟨30671, 30687, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_235 :
    ltS210a_boxOk 4 ⟨30687, 30703, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_236 :
    ltS210a_boxOk 4 ⟨30703, 30719, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_237 :
    ltS210a_boxOk 4 ⟨30719, 30735, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_238 :
    ltS210a_boxOk 4 ⟨30735, 30751, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_239 :
    ltS210a_boxOk 4 ⟨30751, 30767, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_240 :
    ltS210a_boxOk 4 ⟨30767, 30799, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_241 :
    ltS210a_boxOk 4 ⟨30799, 30831, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_242 :
    ltS210a_boxOk 4 ⟨30831, 30863, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_243 :
    ltS210a_boxOk 4 ⟨30863, 30895, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_244 :
    ltS210a_boxOk 4 ⟨30895, 30927, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_245 :
    ltS210a_boxOk 4 ⟨30927, 30959, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_246 :
    ltS210a_boxOk 4 ⟨30959, 30991, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_247 :
    ltS210a_boxOk 4 ⟨30991, 31023, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_248 :
    ltS210a_boxOk 4 ⟨31023, 31055, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_249 :
    ltS210a_boxOk 4 ⟨31055, 31087, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_250 :
    ltS210a_boxOk 4 ⟨31087, 31119, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_251 :
    ltS210a_boxOk 4 ⟨31119, 31151, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_252 :
    ltS210a_boxOk 4 ⟨31151, 31183, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_253 :
    ltS210a_boxOk 4 ⟨31183, 31215, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_254 :
    ltS210a_boxOk 4 ⟨31215, 31247, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_255 :
    ltS210a_boxOk 4 ⟨31247, 31279, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_256 :
    ltS210a_boxOk 4 ⟨31279, 31311, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_257 :
    ltS210a_boxOk 4 ⟨31311, 31343, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_258 :
    ltS210a_boxOk 4 ⟨31343, 31375, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_259 :
    ltS210a_boxOk 4 ⟨31375, 31407, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_260 :
    ltS210a_boxOk 4 ⟨31407, 31439, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_261 :
    ltS210a_boxOk 4 ⟨31439, 31471, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_262 :
    ltS210a_boxOk 4 ⟨31471, 31503, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_263 :
    ltS210a_boxOk 4 ⟨31503, 31535, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_264 :
    ltS210a_boxOk 4 ⟨31535, 31567, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_265 :
    ltS210a_boxOk 4 ⟨31567, 31599, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_266 :
    ltS210a_boxOk 4 ⟨31599, 31631, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_267 :
    ltS210a_boxOk 4 ⟨31631, 31695, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_268 :
    ltS210a_boxOk 4 ⟨31695, 31759, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_269 :
    ltS210a_boxOk 4 ⟨31759, 31823, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_270 :
    ltS210a_boxOk 4 ⟨31823, 31887, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_271 :
    ltS210a_boxOk 4 ⟨31887, 31951, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_272 :
    ltS210a_boxOk 4 ⟨31951, 32015, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_273 :
    ltS210a_boxOk 4 ⟨32015, 32079, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_274 :
    ltS210a_boxOk 4 ⟨32079, 32143, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_275 :
    ltS210a_boxOk 4 ⟨32143, 32207, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_276 :
    ltS210a_boxOk 4 ⟨32207, 32271, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_277 :
    ltS210a_boxOk 4 ⟨32271, 32335, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_278 :
    ltS210a_boxOk 4 ⟨32335, 32399, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_279 :
    ltS210a_boxOk 4 ⟨32399, 32463, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_280 :
    ltS210a_boxOk 4 ⟨32463, 32527, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_281 :
    ltS210a_boxOk 4 ⟨32527, 32591, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_282 :
    ltS210a_boxOk 4 ⟨32591, 32655, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_283 :
    ltS210a_boxOk 4 ⟨32655, 32719, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_284 :
    ltS210a_boxOk 4 ⟨32719, 32783, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_285 :
    ltS210a_boxOk 4 ⟨32783, 32847, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_286 :
    ltS210a_boxOk 4 ⟨32847, 32911, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_287 :
    ltS210a_boxOk 4 ⟨32911, 32975, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_288 :
    ltS210a_boxOk 4 ⟨32975, 33039, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_289 :
    ltS210a_boxOk 4 ⟨33039, 33103, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_290 :
    ltS210a_boxOk 4 ⟨33103, 33167, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_291 :
    ltS210a_boxOk 4 ⟨33167, 33231, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_292 :
    ltS210a_boxOk 4 ⟨33231, 33295, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_293 :
    ltS210a_boxOk 4 ⟨33295, 33359, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_294 :
    ltS210a_boxOk 4 ⟨33359, 33423, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_295 :
    ltS210a_boxOk 4 ⟨33423, 33487, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_296 :
    ltS210a_boxOk 4 ⟨33487, 33551, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_297 :
    ltS210a_boxOk 4 ⟨33551, 33615, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_298 :
    ltS210a_boxOk 4 ⟨33615, 33679, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_299 :
    ltS210a_boxOk 4 ⟨33679, 33743, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_300 :
    ltS210a_boxOk 4 ⟨33743, 33807, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_301 :
    ltS210a_boxOk 4 ⟨33807, 33871, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_302 :
    ltS210a_boxOk 4 ⟨33871, 33935, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_303 :
    ltS210a_boxOk 4 ⟨33935, 33999, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_304 :
    ltS210a_boxOk 4 ⟨33999, 34063, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_305 :
    ltS210a_boxOk 4 ⟨34063, 34127, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_306 :
    ltS210a_boxOk 4 ⟨34127, 34191, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_307 :
    ltS210a_boxOk 4 ⟨34191, 34255, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_308 :
    ltS210a_boxOk 4 ⟨34255, 34319, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_309 :
    ltS210a_boxOk 4 ⟨34319, 34383, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_310 :
    ltS210a_boxOk 4 ⟨34383, 34447, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_311 :
    ltS210a_boxOk 4 ⟨34447, 34511, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_312 :
    ltS210a_boxOk 4 ⟨34511, 34639, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_313 :
    ltS210a_boxOk 4 ⟨34639, 34767, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_314 :
    ltS210a_boxOk 4 ⟨34767, 34895, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_315 :
    ltS210a_boxOk 4 ⟨34895, 35023, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_316 :
    ltS210a_boxOk 4 ⟨35023, 35151, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_317 :
    ltS210a_boxOk 4 ⟨35151, 35279, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_318 :
    ltS210a_boxOk 4 ⟨35279, 35407, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_319 :
    ltS210a_boxOk 4 ⟨35407, 35535, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_320 :
    ltS210a_boxOk 4 ⟨35535, 35663, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_321 :
    ltS210a_boxOk 4 ⟨35663, 35791, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_322 :
    ltS210a_boxOk 4 ⟨35791, 35919, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_323 :
    ltS210a_boxOk 4 ⟨35919, 36047, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_324 :
    ltS210a_boxOk 4 ⟨36047, 36175, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_325 :
    ltS210a_boxOk 4 ⟨36175, 36303, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_326 :
    ltS210a_boxOk 4 ⟨36303, 36431, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_327 :
    ltS210a_boxOk 4 ⟨36431, 36559, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_328 :
    ltS210a_boxOk 4 ⟨36559, 36687, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_329 :
    ltS210a_boxOk 4 ⟨36687, 36815, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_330 :
    ltS210a_boxOk 4 ⟨36815, 36943, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_331 :
    ltS210a_boxOk 4 ⟨36943, 37071, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_332 :
    ltS210a_boxOk 4 ⟨37071, 37199, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_333 :
    ltS210a_boxOk 4 ⟨37199, 37327, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_334 :
    ltS210a_boxOk 4 ⟨37327, 37455, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_335 :
    ltS210a_boxOk 4 ⟨37455, 37583, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_336 :
    ltS210a_boxOk 4 ⟨37583, 37711, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_337 :
    ltS210a_boxOk 4 ⟨37711, 37839, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_338 :
    ltS210a_boxOk 4 ⟨37839, 37967, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_339 :
    ltS210a_boxOk 4 ⟨37967, 38095, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_340 :
    ltS210a_boxOk 4 ⟨38095, 38223, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_341 :
    ltS210a_boxOk 4 ⟨38223, 38351, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_342 :
    ltS210a_boxOk 4 ⟨38351, 38479, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_343 :
    ltS210a_boxOk 4 ⟨38479, 38607, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_344 :
    ltS210a_boxOk 4 ⟨38607, 38735, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_345 :
    ltS210a_boxOk 4 ⟨38735, 38863, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_346 :
    ltS210a_boxOk 4 ⟨38863, 38991, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_347 :
    ltS210a_boxOk 4 ⟨38991, 39119, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_348 :
    ltS210a_boxOk 4 ⟨39119, 39247, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_349 :
    ltS210a_boxOk 4 ⟨39247, 39375, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_350 :
    ltS210a_boxOk 4 ⟨39375, 39503, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_351 :
    ltS210a_boxOk 4 ⟨39503, 39631, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_352 :
    ltS210a_boxOk 4 ⟨39631, 39759, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_353 :
    ltS210a_boxOk 4 ⟨39759, 39887, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_354 :
    ltS210a_boxOk 4 ⟨39887, 40015, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_355 :
    ltS210a_boxOk 4 ⟨40015, 40143, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_356 :
    ltS210a_boxOk 4 ⟨40143, 40271, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_357 :
    ltS210a_boxOk 4 ⟨40271, 40399, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_358 :
    ltS210a_boxOk 4 ⟨40399, 40527, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_359 :
    ltS210a_boxOk 4 ⟨40527, 40655, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_360 :
    ltS210a_boxOk 4 ⟨40655, 40783, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_361 :
    ltS210a_boxOk 4 ⟨40783, 40911, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_362 :
    ltS210a_boxOk 4 ⟨40911, 41039, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_363 :
    ltS210a_boxOk 4 ⟨41039, 41167, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_364 :
    ltS210a_boxOk 4 ⟨41167, 41295, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_365 :
    ltS210a_boxOk 4 ⟨41295, 41423, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_366 :
    ltS210a_boxOk 4 ⟨41423, 41551, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_367 :
    ltS210a_boxOk 4 ⟨41551, 41679, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_368 :
    ltS210a_boxOk 4 ⟨41679, 41807, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_369 :
    ltS210a_boxOk 4 ⟨41807, 41935, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_370 :
    ltS210a_boxOk 4 ⟨41935, 42063, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_371 :
    ltS210a_boxOk 4 ⟨42063, 42191, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_372 :
    ltS210a_boxOk 4 ⟨42191, 42319, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_373 :
    ltS210a_boxOk 4 ⟨42319, 42447, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_374 :
    ltS210a_boxOk 4 ⟨42447, 42575, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_375 :
    ltS210a_boxOk 4 ⟨42575, 42703, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_376 :
    ltS210a_boxOk 4 ⟨42703, 42831, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_377 :
    ltS210a_boxOk 4 ⟨42831, 42959, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_378 :
    ltS210a_boxOk 4 ⟨42959, 43087, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_379 :
    ltS210a_boxOk 4 ⟨43087, 43215, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_380 :
    ltS210a_boxOk 4 ⟨43215, 43343, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_381 :
    ltS210a_boxOk 4 ⟨43343, 43471, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_382 :
    ltS210a_boxOk 4 ⟨43471, 43599, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_383 :
    ltS210a_boxOk 4 ⟨43599, 43727, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_384 :
    ltS210a_boxOk 4 ⟨43727, 43855, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_385 :
    ltS210a_boxOk 4 ⟨43855, 43983, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_386 :
    ltS210a_boxOk 4 ⟨43983, 44111, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_387 :
    ltS210a_boxOk 4 ⟨44111, 44239, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_388 :
    ltS210a_boxOk 4 ⟨44239, 44367, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_389 :
    ltS210a_boxOk 4 ⟨44367, 44495, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_390 :
    ltS210a_boxOk 4 ⟨44495, 44623, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_391 :
    ltS210a_boxOk 4 ⟨44623, 44751, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_392 :
    ltS210a_boxOk 4 ⟨44751, 44879, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_393 :
    ltS210a_boxOk 4 ⟨44879, 45007, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_394 :
    ltS210a_boxOk 4 ⟨45007, 45135, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_395 :
    ltS210a_boxOk 4 ⟨45135, 45263, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_396 :
    ltS210a_boxOk 4 ⟨45263, 45391, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_397 :
    ltS210a_boxOk 4 ⟨45391, 45519, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_398 :
    ltS210a_boxOk 4 ⟨45519, 45647, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_399 :
    ltS210a_boxOk 4 ⟨45647, 45775, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_400 :
    ltS210a_boxOk 4 ⟨45775, 45903, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_401 :
    ltS210a_boxOk 4 ⟨45903, 46031, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_402 :
    ltS210a_boxOk 4 ⟨46031, 46159, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_403 :
    ltS210a_boxOk 4 ⟨46159, 46287, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_404 :
    ltS210a_boxOk 4 ⟨46287, 46415, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_405 :
    ltS210a_boxOk 4 ⟨46415, 46543, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_406 :
    ltS210a_boxOk 4 ⟨46543, 46671, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_407 :
    ltS210a_boxOk 4 ⟨46671, 46799, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_408 :
    ltS210a_boxOk 4 ⟨46799, 46927, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_409 :
    ltS210a_boxOk 4 ⟨46927, 47055, 4096, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_410 :
    ltS210a_boxOk 4 ⟨47055, 47183, 4096, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_411 :
    ltS210a_boxOk 4 ⟨47183, 47311, 4096, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_412 :
    ltS210a_boxOk 4 ⟨47311, 47567, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_413 :
    ltS210a_boxOk 4 ⟨47567, 47823, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_414 :
    ltS210a_boxOk 4 ⟨47823, 48079, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_415 :
    ltS210a_boxOk 4 ⟨48079, 48335, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_416 :
    ltS210a_boxOk 4 ⟨48335, 48591, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_417 :
    ltS210a_boxOk 4 ⟨48591, 48847, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_418 :
    ltS210a_boxOk 4 ⟨48847, 49103, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_419 :
    ltS210a_boxOk 4 ⟨49103, 49359, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_420 :
    ltS210a_boxOk 4 ⟨49359, 49615, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_421 :
    ltS210a_boxOk 4 ⟨49615, 49871, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_422 :
    ltS210a_boxOk 4 ⟨49871, 50127, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_423 :
    ltS210a_boxOk 4 ⟨50127, 50383, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_424 :
    ltS210a_boxOk 4 ⟨50383, 50639, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_425 :
    ltS210a_boxOk 4 ⟨50639, 50895, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_426 :
    ltS210a_boxOk 4 ⟨50895, 51151, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_427 :
    ltS210a_boxOk 4 ⟨51151, 51407, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_428 :
    ltS210a_boxOk 4 ⟨51407, 51663, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_429 :
    ltS210a_boxOk 4 ⟨51663, 51919, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_430 :
    ltS210a_boxOk 4 ⟨51919, 52175, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_431 :
    ltS210a_boxOk 4 ⟨52175, 52431, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_432 :
    ltS210a_boxOk 4 ⟨52431, 52687, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_433 :
    ltS210a_boxOk 4 ⟨52687, 52943, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_434 :
    ltS210a_boxOk 4 ⟨52943, 53199, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_435 :
    ltS210a_boxOk 4 ⟨53199, 53455, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_436 :
    ltS210a_boxOk 4 ⟨53455, 53711, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_437 :
    ltS210a_boxOk 4 ⟨53711, 53967, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_438 :
    ltS210a_boxOk 4 ⟨53967, 54223, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_439 :
    ltS210a_boxOk 4 ⟨54223, 54479, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_440 :
    ltS210a_boxOk 4 ⟨54479, 54735, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_441 :
    ltS210a_boxOk 4 ⟨54735, 54991, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_442 :
    ltS210a_boxOk 4 ⟨54991, 55503, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_443 :
    ltS210a_boxOk 4 ⟨55503, 56015, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_444 :
    ltS210a_boxOk 4 ⟨56015, 56527, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_445 :
    ltS210a_boxOk 4 ⟨56527, 57039, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_446 :
    ltS210a_boxOk 4 ⟨57039, 57551, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_447 :
    ltS210a_boxOk 4 ⟨57551, 58063, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_448 :
    ltS210a_boxOk 4 ⟨58063, 58575, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_449 :
    ltS210a_boxOk 4 ⟨58575, 59087, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_450 :
    ltS210a_boxOk 4 ⟨59087, 59599, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_451 :
    ltS210a_boxOk 4 ⟨59599, 60111, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_452 :
    ltS210a_boxOk 4 ⟨60111, 60623, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_453 :
    ltS210a_boxOk 4 ⟨60623, 61135, 4096, 23, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_454 :
    ltS210a_boxOk 4 ⟨61135, 61647, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_455 :
    ltS210a_boxOk 4 ⟨61647, 62159, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_456 :
    ltS210a_boxOk 4 ⟨62159, 62671, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_457 :
    ltS210a_boxOk 4 ⟨62671, 63183, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_458 :
    ltS210a_boxOk 4 ⟨63183, 63695, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_459 :
    ltS210a_boxOk 4 ⟨63695, 64207, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_460 :
    ltS210a_boxOk 4 ⟨64207, 64719, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_461 :
    ltS210a_boxOk 4 ⟨64719, 65231, 4096, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_462 :
    ltS210a_boxOk 4 ⟨65231, 65743, 4096, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_463 :
    ltS210a_boxOk 4 ⟨65743, 66255, 4096, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_464 :
    ltS210a_boxOk 4 ⟨66255, 66767, 4096, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_465 :
    ltS210a_boxOk 4 ⟨66767, 67279, 4096, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_466 :
    ltS210a_boxOk 4 ⟨67279, 68303, 4096, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_467 :
    ltS210a_boxOk 4 ⟨68303, 69327, 4096, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_468 :
    ltS210a_boxOk 4 ⟨69327, 70351, 4096, 22, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_469 :
    ltS210a_boxOk 4 ⟨70351, 71375, 4096, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_470 :
    ltS210a_boxOk 4 ⟨71375, 72399, 4096, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_471 :
    ltS210a_boxOk 4 ⟨72399, 73423, 4096, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_472 :
    ltS210a_boxOk 4 ⟨73423, 74447, 4096, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_473 :
    ltS210a_boxOk 4 ⟨74447, 75471, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_474 :
    ltS210a_boxOk 4 ⟨75471, 76495, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_475 :
    ltS210a_boxOk 4 ⟨76495, 77519, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_476 :
    ltS210a_boxOk 4 ⟨77519, 78543, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_477 :
    ltS210a_boxOk 4 ⟨78543, 79567, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_478 :
    ltS210a_boxOk 4 ⟨79567, 80591, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_479 :
    ltS210a_boxOk 4 ⟨80591, 81615, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_480 :
    ltS210a_boxOk 4 ⟨81615, 82639, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_481 :
    ltS210a_boxOk 4 ⟨82639, 83663, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_482 :
    ltS210a_boxOk 4 ⟨83663, 84687, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_483 :
    ltS210a_boxOk 4 ⟨84687, 85711, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_484 :
    ltS210a_boxOk 4 ⟨85711, 86735, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_485 :
    ltS210a_boxOk 4 ⟨86735, 87759, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_486 :
    ltS210a_boxOk 4 ⟨87759, 88783, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_487 :
    ltS210a_boxOk 4 ⟨88783, 89807, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_488 :
    ltS210a_boxOk 4 ⟨89807, 90831, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_489 :
    ltS210a_boxOk 4 ⟨90831, 92879, 4096, 19, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_490 :
    ltS210a_boxOk 4 ⟨92879, 94927, 4096, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_491 :
    ltS210a_boxOk 4 ⟨94927, 96975, 4096, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_492 :
    ltS210a_boxOk 4 ⟨96975, 99023, 4096, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_493 :
    ltS210a_boxOk 4 ⟨99023, 101071, 4096, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_494 :
    ltS210a_boxOk 4 ⟨101071, 103119, 4096, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_495 :
    ltS210a_boxOk 4 ⟨103119, 105167, 4096, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_496 :
    ltS210a_boxOk 4 ⟨105167, 107215, 4096, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_497 :
    ltS210a_boxOk 4 ⟨107215, 109263, 4096, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_498 :
    ltS210a_boxOk 4 ⟨109263, 111311, 4096, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_499 :
    ltS210a_boxOk 4 ⟨111311, 113359, 4096, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_500 :
    ltS210a_boxOk 4 ⟨113359, 115407, 4096, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_501 :
    ltS210a_boxOk 4 ⟨115407, 117455, 4096, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_502 :
    ltS210a_boxOk 4 ⟨117455, 119503, 4096, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_503 :
    ltS210a_boxOk 4 ⟨119503, 121551, 4096, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_504 :
    ltS210a_boxOk 4 ⟨121551, 123599, 4096, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_505 :
    ltS210a_boxOk 4 ⟨123599, 125647, 4096, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_506 :
    ltS210a_boxOk 4 ⟨125647, 127695, 4096, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_507 :
    ltS210a_boxOk 4 ⟨127695, 129743, 4096, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_508 :
    ltS210a_boxOk 4 ⟨129743, 131791, 4096, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_509 :
    ltS210a_boxOk 4 ⟨131791, 133839, 4096, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_510 :
    ltS210a_boxOk 4 ⟨133839, 137935, 4096, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_511 :
    ltS210a_boxOk 4 ⟨137935, 142031, 4096, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_512 :
    ltS210a_boxOk 4 ⟨142031, 146127, 4096, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_513 :
    ltS210a_boxOk 4 ⟨146127, 150223, 4096, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_514 :
    ltS210a_boxOk 4 ⟨150223, 154319, 4096, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_515 :
    ltS210a_boxOk 4 ⟨154319, 158415, 4096, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_516 :
    ltS210a_boxOk 4 ⟨158415, 162511, 4096, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_517 :
    ltS210a_boxOk 4 ⟨162511, 166607, 4096, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_518 :
    ltS210a_boxOk 4 ⟨166607, 170703, 4096, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_519 :
    ltS210a_boxOk 4 ⟨170703, 174799, 4096, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_520 :
    ltS210a_boxOk 4 ⟨174799, 178895, 4096, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_521 :
    ltS210a_boxOk 4 ⟨178895, 182991, 4096, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_522 :
    ltS210a_boxOk 4 ⟨182991, 187087, 4096, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_523 :
    ltS210a_boxOk 4 ⟨187087, 191183, 4096, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_524 :
    ltS210a_boxOk 4 ⟨191183, 195279, 4096, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_525 :
    ltS210a_boxOk 4 ⟨195279, 199375, 4096, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_526 :
    ltS210a_boxOk 4 ⟨199375, 203471, 4096, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_527 :
    ltS210a_boxOk 4 ⟨203471, 207567, 4096, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_528 :
    ltS210a_boxOk 4 ⟨207567, 211663, 4096, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_529 :
    ltS210a_boxOk 4 ⟨211663, 215759, 4096, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_530 :
    ltS210a_boxOk 4 ⟨215759, 219855, 4096, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_531 :
    ltS210a_boxOk 4 ⟨219855, 228047, 4096, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_532 :
    ltS210a_boxOk 4 ⟨228047, 236239, 4096, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_533 :
    ltS210a_boxOk 4 ⟨472478, 481999, 8192, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_534 :
    ltS210a_boxOk 4 ⟨481999, 491520, 8192, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      21919 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      5 1 (ltS210a_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_59 <|
  hr
private theorem ltS210a_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      27615 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      21919 4096 (ltS210a_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_119 <|
  hr
private theorem ltS210a_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      30079 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      27615 4096 (ltS210a_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_179 <|
  hr
private theorem ltS210a_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      30767 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      30079 4096 (ltS210a_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_239 <|
  hr
private theorem ltS210a_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      33743 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      30767 4096 (ltS210a_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_299 <|
  hr
private theorem ltS210a_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      40655 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      33743 4096 (ltS210a_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_359 <|
  hr
private theorem ltS210a_sp4_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      49359 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      40655 4096 (ltS210a_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_419 <|
  hr
private theorem ltS210a_sp4_ok_s7 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      81615 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      49359 4096 (ltS210a_sp4_boxes_c7 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_472 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_473 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_474 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_475 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_476 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_477 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_478 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_479 <|
  hr
private theorem ltS210a_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      81615 4096 ltS210a_sp4_boxes_c8 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_480 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_481 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_482 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_483 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_484 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_485 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_486 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_487 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_488 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_489 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_490 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_491 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_492 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_493 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_494 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_495 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_496 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_497 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_498 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_499 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_500 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_501 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_502 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_503 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_504 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_505 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_506 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_507 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_508 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_509 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_510 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_511 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_512 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_513 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_514 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_515 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_516 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_517 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_518 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_519 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_520 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_521 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_522 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_523 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_524 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_525 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_526 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_527 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_528 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_529 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_530 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_531 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_532 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_533 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp4_534 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210a_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      4 60 1
      5 1 ltS210a_sp4_boxes = true :=
  ltS210a_sp4_ok_s0 <|
  ltS210a_sp4_ok_s1 <|
  ltS210a_sp4_ok_s2 <|
  ltS210a_sp4_ok_s3 <|
  ltS210a_sp4_ok_s4 <|
  ltS210a_sp4_ok_s5 <|
  ltS210a_sp4_ok_s6 <|
  ltS210a_sp4_ok_s7 <|
  ltS210a_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
