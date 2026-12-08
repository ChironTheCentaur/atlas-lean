/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210bCore

/-!
# Single Spin Chunk 1 for `[0.505980, 0.506000] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS210b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210b_sp4_0 :
    ltS210b_boxOk 4 ⟨5120, 5121, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_1 :
    ltS210b_boxOk 4 ⟨5121, 5122, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_2 :
    ltS210b_boxOk 4 ⟨5122, 5123, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_3 :
    ltS210b_boxOk 4 ⟨5123, 5124, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_4 :
    ltS210b_boxOk 4 ⟨5124, 5125, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_5 :
    ltS210b_boxOk 4 ⟨10250, 10251, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_6 :
    ltS210b_boxOk 4 ⟨10251, 10252, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_7 :
    ltS210b_boxOk 4 ⟨10252, 10253, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_8 :
    ltS210b_boxOk 4 ⟨20506, 20507, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_9 :
    ltS210b_boxOk 4 ⟨20507, 20508, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_10 :
    ltS210b_boxOk 4 ⟨20508, 20509, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_11 :
    ltS210b_boxOk 4 ⟨20509, 20510, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_12 :
    ltS210b_boxOk 4 ⟨20510, 20511, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_13 :
    ltS210b_boxOk 4 ⟨20511, 20512, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_14 :
    ltS210b_boxOk 4 ⟨20512, 20513, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_15 :
    ltS210b_boxOk 4 ⟨20513, 20515, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_16 :
    ltS210b_boxOk 4 ⟨20515, 20517, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_17 :
    ltS210b_boxOk 4 ⟨20517, 20519, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_18 :
    ltS210b_boxOk 4 ⟨20519, 20523, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_19 :
    ltS210b_boxOk 4 ⟨20523, 20527, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_20 :
    ltS210b_boxOk 4 ⟨20527, 20531, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_21 :
    ltS210b_boxOk 4 ⟨20531, 20535, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_22 :
    ltS210b_boxOk 4 ⟨20535, 20543, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_23 :
    ltS210b_boxOk 4 ⟨20543, 20551, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_24 :
    ltS210b_boxOk 4 ⟨20551, 20559, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_25 :
    ltS210b_boxOk 4 ⟨20559, 20567, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_26 :
    ltS210b_boxOk 4 ⟨20567, 20575, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_27 :
    ltS210b_boxOk 4 ⟨20575, 20591, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_28 :
    ltS210b_boxOk 4 ⟨20591, 20607, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_29 :
    ltS210b_boxOk 4 ⟨20607, 20623, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_30 :
    ltS210b_boxOk 4 ⟨20623, 20639, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_31 :
    ltS210b_boxOk 4 ⟨20639, 20655, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_32 :
    ltS210b_boxOk 4 ⟨20655, 20671, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_33 :
    ltS210b_boxOk 4 ⟨20671, 20687, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_34 :
    ltS210b_boxOk 4 ⟨20687, 20703, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_35 :
    ltS210b_boxOk 4 ⟨20703, 20735, 4096, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_36 :
    ltS210b_boxOk 4 ⟨20735, 20767, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_37 :
    ltS210b_boxOk 4 ⟨20767, 20799, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_38 :
    ltS210b_boxOk 4 ⟨20799, 20831, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_39 :
    ltS210b_boxOk 4 ⟨20831, 20863, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_40 :
    ltS210b_boxOk 4 ⟨20863, 20895, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_41 :
    ltS210b_boxOk 4 ⟨20895, 20927, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_42 :
    ltS210b_boxOk 4 ⟨20927, 20959, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_43 :
    ltS210b_boxOk 4 ⟨20959, 20991, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_44 :
    ltS210b_boxOk 4 ⟨20991, 21023, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_45 :
    ltS210b_boxOk 4 ⟨21023, 21055, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_46 :
    ltS210b_boxOk 4 ⟨21055, 21087, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_47 :
    ltS210b_boxOk 4 ⟨21087, 21151, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_48 :
    ltS210b_boxOk 4 ⟨21151, 21215, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_49 :
    ltS210b_boxOk 4 ⟨21215, 21279, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_50 :
    ltS210b_boxOk 4 ⟨21279, 21343, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_51 :
    ltS210b_boxOk 4 ⟨21343, 21407, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_52 :
    ltS210b_boxOk 4 ⟨21407, 21471, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_53 :
    ltS210b_boxOk 4 ⟨21471, 21535, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_54 :
    ltS210b_boxOk 4 ⟨21535, 21599, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_55 :
    ltS210b_boxOk 4 ⟨21599, 21663, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_56 :
    ltS210b_boxOk 4 ⟨21663, 21727, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_57 :
    ltS210b_boxOk 4 ⟨21727, 21791, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_58 :
    ltS210b_boxOk 4 ⟨21791, 21855, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_59 :
    ltS210b_boxOk 4 ⟨21855, 21919, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_60 :
    ltS210b_boxOk 4 ⟨21919, 21983, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_61 :
    ltS210b_boxOk 4 ⟨21983, 22047, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_62 :
    ltS210b_boxOk 4 ⟨22047, 22111, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_63 :
    ltS210b_boxOk 4 ⟨22111, 22175, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_64 :
    ltS210b_boxOk 4 ⟨22175, 22239, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_65 :
    ltS210b_boxOk 4 ⟨22239, 22303, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_66 :
    ltS210b_boxOk 4 ⟨22303, 22367, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_67 :
    ltS210b_boxOk 4 ⟨22367, 22431, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_68 :
    ltS210b_boxOk 4 ⟨22431, 22495, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_69 :
    ltS210b_boxOk 4 ⟨22495, 22559, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_70 :
    ltS210b_boxOk 4 ⟨22559, 22623, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_71 :
    ltS210b_boxOk 4 ⟨22623, 22687, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_72 :
    ltS210b_boxOk 4 ⟨22687, 22815, 4096, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_73 :
    ltS210b_boxOk 4 ⟨22815, 22943, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_74 :
    ltS210b_boxOk 4 ⟨22943, 23071, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_75 :
    ltS210b_boxOk 4 ⟨23071, 23199, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_76 :
    ltS210b_boxOk 4 ⟨23199, 23327, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_77 :
    ltS210b_boxOk 4 ⟨23327, 23455, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_78 :
    ltS210b_boxOk 4 ⟨23455, 23583, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_79 :
    ltS210b_boxOk 4 ⟨23583, 23711, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_80 :
    ltS210b_boxOk 4 ⟨23711, 23839, 4096, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_81 :
    ltS210b_boxOk 4 ⟨23839, 23967, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_82 :
    ltS210b_boxOk 4 ⟨23967, 24095, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_83 :
    ltS210b_boxOk 4 ⟨24095, 24223, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_84 :
    ltS210b_boxOk 4 ⟨24223, 24351, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_85 :
    ltS210b_boxOk 4 ⟨24351, 24479, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_86 :
    ltS210b_boxOk 4 ⟨24479, 24607, 4096, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_87 :
    ltS210b_boxOk 4 ⟨24607, 24735, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_88 :
    ltS210b_boxOk 4 ⟨24735, 24863, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_89 :
    ltS210b_boxOk 4 ⟨24863, 24991, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_90 :
    ltS210b_boxOk 4 ⟨24991, 25119, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_91 :
    ltS210b_boxOk 4 ⟨25119, 25247, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_92 :
    ltS210b_boxOk 4 ⟨25247, 25375, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_93 :
    ltS210b_boxOk 4 ⟨25375, 25503, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_94 :
    ltS210b_boxOk 4 ⟨25503, 25631, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_95 :
    ltS210b_boxOk 4 ⟨25631, 25759, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_96 :
    ltS210b_boxOk 4 ⟨25759, 25887, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_97 :
    ltS210b_boxOk 4 ⟨25887, 26015, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_98 :
    ltS210b_boxOk 4 ⟨26015, 26143, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_99 :
    ltS210b_boxOk 4 ⟨26143, 26271, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_100 :
    ltS210b_boxOk 4 ⟨26271, 26399, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_101 :
    ltS210b_boxOk 4 ⟨26399, 26463, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_102 :
    ltS210b_boxOk 4 ⟨26463, 26527, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_103 :
    ltS210b_boxOk 4 ⟨26527, 26591, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_104 :
    ltS210b_boxOk 4 ⟨26591, 26655, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_105 :
    ltS210b_boxOk 4 ⟨26655, 26719, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_106 :
    ltS210b_boxOk 4 ⟨26719, 26783, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_107 :
    ltS210b_boxOk 4 ⟨26783, 26847, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_108 :
    ltS210b_boxOk 4 ⟨26847, 26911, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_109 :
    ltS210b_boxOk 4 ⟨26911, 26975, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_110 :
    ltS210b_boxOk 4 ⟨26975, 27039, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_111 :
    ltS210b_boxOk 4 ⟨27039, 27103, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_112 :
    ltS210b_boxOk 4 ⟨27103, 27167, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_113 :
    ltS210b_boxOk 4 ⟨27167, 27231, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_114 :
    ltS210b_boxOk 4 ⟨27231, 27295, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_115 :
    ltS210b_boxOk 4 ⟨27295, 27359, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_116 :
    ltS210b_boxOk 4 ⟨27359, 27423, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_117 :
    ltS210b_boxOk 4 ⟨27423, 27487, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_118 :
    ltS210b_boxOk 4 ⟨27487, 27551, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_119 :
    ltS210b_boxOk 4 ⟨27551, 27615, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_120 :
    ltS210b_boxOk 4 ⟨27615, 27679, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_121 :
    ltS210b_boxOk 4 ⟨27679, 27743, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_122 :
    ltS210b_boxOk 4 ⟨27743, 27807, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_123 :
    ltS210b_boxOk 4 ⟨27807, 27871, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_124 :
    ltS210b_boxOk 4 ⟨27871, 27935, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_125 :
    ltS210b_boxOk 4 ⟨27935, 27999, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_126 :
    ltS210b_boxOk 4 ⟨27999, 28063, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_127 :
    ltS210b_boxOk 4 ⟨28063, 28127, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_128 :
    ltS210b_boxOk 4 ⟨28127, 28191, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_129 :
    ltS210b_boxOk 4 ⟨28191, 28255, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_130 :
    ltS210b_boxOk 4 ⟨28255, 28319, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_131 :
    ltS210b_boxOk 4 ⟨28319, 28383, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_132 :
    ltS210b_boxOk 4 ⟨28383, 28447, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_133 :
    ltS210b_boxOk 4 ⟨28447, 28511, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_134 :
    ltS210b_boxOk 4 ⟨28511, 28575, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_135 :
    ltS210b_boxOk 4 ⟨28575, 28639, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_136 :
    ltS210b_boxOk 4 ⟨28639, 28703, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_137 :
    ltS210b_boxOk 4 ⟨28703, 28767, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_138 :
    ltS210b_boxOk 4 ⟨28767, 28831, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_139 :
    ltS210b_boxOk 4 ⟨28831, 28895, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_140 :
    ltS210b_boxOk 4 ⟨28895, 28959, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_141 :
    ltS210b_boxOk 4 ⟨28959, 29023, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_142 :
    ltS210b_boxOk 4 ⟨29023, 29087, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_143 :
    ltS210b_boxOk 4 ⟨29087, 29119, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_144 :
    ltS210b_boxOk 4 ⟨29119, 29151, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_145 :
    ltS210b_boxOk 4 ⟨29151, 29183, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_146 :
    ltS210b_boxOk 4 ⟨29183, 29215, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_147 :
    ltS210b_boxOk 4 ⟨29215, 29247, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_148 :
    ltS210b_boxOk 4 ⟨29247, 29279, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_149 :
    ltS210b_boxOk 4 ⟨29279, 29311, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_150 :
    ltS210b_boxOk 4 ⟨29311, 29343, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_151 :
    ltS210b_boxOk 4 ⟨29343, 29375, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_152 :
    ltS210b_boxOk 4 ⟨29375, 29407, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_153 :
    ltS210b_boxOk 4 ⟨29407, 29439, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_154 :
    ltS210b_boxOk 4 ⟨29439, 29471, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_155 :
    ltS210b_boxOk 4 ⟨29471, 29503, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_156 :
    ltS210b_boxOk 4 ⟨29503, 29535, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_157 :
    ltS210b_boxOk 4 ⟨29535, 29567, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_158 :
    ltS210b_boxOk 4 ⟨29567, 29599, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_159 :
    ltS210b_boxOk 4 ⟨29599, 29631, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_160 :
    ltS210b_boxOk 4 ⟨29631, 29663, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_161 :
    ltS210b_boxOk 4 ⟨29663, 29695, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_162 :
    ltS210b_boxOk 4 ⟨29695, 29727, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_163 :
    ltS210b_boxOk 4 ⟨29727, 29759, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_164 :
    ltS210b_boxOk 4 ⟨29759, 29791, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_165 :
    ltS210b_boxOk 4 ⟨29791, 29823, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_166 :
    ltS210b_boxOk 4 ⟨29823, 29855, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_167 :
    ltS210b_boxOk 4 ⟨29855, 29887, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_168 :
    ltS210b_boxOk 4 ⟨29887, 29903, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_169 :
    ltS210b_boxOk 4 ⟨29903, 29919, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_170 :
    ltS210b_boxOk 4 ⟨29919, 29935, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_171 :
    ltS210b_boxOk 4 ⟨29935, 29951, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_172 :
    ltS210b_boxOk 4 ⟨29951, 29967, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_173 :
    ltS210b_boxOk 4 ⟨29967, 29983, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_174 :
    ltS210b_boxOk 4 ⟨29983, 29999, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_175 :
    ltS210b_boxOk 4 ⟨29999, 30015, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_176 :
    ltS210b_boxOk 4 ⟨30015, 30031, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_177 :
    ltS210b_boxOk 4 ⟨30031, 30047, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_178 :
    ltS210b_boxOk 4 ⟨30047, 30063, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_179 :
    ltS210b_boxOk 4 ⟨30063, 30079, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_180 :
    ltS210b_boxOk 4 ⟨30079, 30095, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_181 :
    ltS210b_boxOk 4 ⟨30095, 30111, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_182 :
    ltS210b_boxOk 4 ⟨30111, 30127, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_183 :
    ltS210b_boxOk 4 ⟨30127, 30143, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_184 :
    ltS210b_boxOk 4 ⟨30143, 30159, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_185 :
    ltS210b_boxOk 4 ⟨30159, 30175, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_186 :
    ltS210b_boxOk 4 ⟨30175, 30183, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_187 :
    ltS210b_boxOk 4 ⟨30183, 30191, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_188 :
    ltS210b_boxOk 4 ⟨30191, 30199, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_189 :
    ltS210b_boxOk 4 ⟨30199, 30207, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_190 :
    ltS210b_boxOk 4 ⟨30207, 30215, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_191 :
    ltS210b_boxOk 4 ⟨30215, 30223, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_192 :
    ltS210b_boxOk 4 ⟨30223, 30231, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_193 :
    ltS210b_boxOk 4 ⟨30231, 30239, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_194 :
    ltS210b_boxOk 4 ⟨30239, 30247, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_195 :
    ltS210b_boxOk 4 ⟨30247, 30255, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_196 :
    ltS210b_boxOk 4 ⟨30255, 30263, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_197 :
    ltS210b_boxOk 4 ⟨30263, 30271, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_198 :
    ltS210b_boxOk 4 ⟨30271, 30279, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_199 :
    ltS210b_boxOk 4 ⟨30279, 30287, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_200 :
    ltS210b_boxOk 4 ⟨30287, 30295, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_201 :
    ltS210b_boxOk 4 ⟨30295, 30303, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_202 :
    ltS210b_boxOk 4 ⟨30303, 30311, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_203 :
    ltS210b_boxOk 4 ⟨30311, 30319, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_204 :
    ltS210b_boxOk 4 ⟨30319, 30327, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_205 :
    ltS210b_boxOk 4 ⟨30327, 30335, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_206 :
    ltS210b_boxOk 4 ⟨30335, 30343, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_207 :
    ltS210b_boxOk 4 ⟨30343, 30351, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_208 :
    ltS210b_boxOk 4 ⟨30351, 30359, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_209 :
    ltS210b_boxOk 4 ⟨30359, 30367, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_210 :
    ltS210b_boxOk 4 ⟨30367, 30375, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_211 :
    ltS210b_boxOk 4 ⟨30375, 30383, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_212 :
    ltS210b_boxOk 4 ⟨30383, 30391, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_213 :
    ltS210b_boxOk 4 ⟨30391, 30399, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_214 :
    ltS210b_boxOk 4 ⟨30399, 30407, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_215 :
    ltS210b_boxOk 4 ⟨30407, 30415, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_216 :
    ltS210b_boxOk 4 ⟨30415, 30423, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_217 :
    ltS210b_boxOk 4 ⟨30423, 30431, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_218 :
    ltS210b_boxOk 4 ⟨30431, 30439, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_219 :
    ltS210b_boxOk 4 ⟨30439, 30447, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_220 :
    ltS210b_boxOk 4 ⟨30447, 30455, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_221 :
    ltS210b_boxOk 4 ⟨30455, 30463, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_222 :
    ltS210b_boxOk 4 ⟨30463, 30471, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_223 :
    ltS210b_boxOk 4 ⟨30471, 30479, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_224 :
    ltS210b_boxOk 4 ⟨30479, 30495, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_225 :
    ltS210b_boxOk 4 ⟨30495, 30511, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_226 :
    ltS210b_boxOk 4 ⟨30511, 30527, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_227 :
    ltS210b_boxOk 4 ⟨30527, 30543, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_228 :
    ltS210b_boxOk 4 ⟨30543, 30559, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_229 :
    ltS210b_boxOk 4 ⟨30559, 30575, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_230 :
    ltS210b_boxOk 4 ⟨30575, 30591, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_231 :
    ltS210b_boxOk 4 ⟨30591, 30607, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_232 :
    ltS210b_boxOk 4 ⟨30607, 30623, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_233 :
    ltS210b_boxOk 4 ⟨30623, 30639, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_234 :
    ltS210b_boxOk 4 ⟨30639, 30655, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_235 :
    ltS210b_boxOk 4 ⟨30655, 30671, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_236 :
    ltS210b_boxOk 4 ⟨30671, 30687, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_237 :
    ltS210b_boxOk 4 ⟨30687, 30703, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_238 :
    ltS210b_boxOk 4 ⟨30703, 30719, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_239 :
    ltS210b_boxOk 4 ⟨30719, 30735, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_240 :
    ltS210b_boxOk 4 ⟨30735, 30751, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_241 :
    ltS210b_boxOk 4 ⟨30751, 30767, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_242 :
    ltS210b_boxOk 4 ⟨30767, 30783, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_243 :
    ltS210b_boxOk 4 ⟨30783, 30815, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_244 :
    ltS210b_boxOk 4 ⟨30815, 30847, 4096, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_245 :
    ltS210b_boxOk 4 ⟨30847, 30879, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_246 :
    ltS210b_boxOk 4 ⟨30879, 30911, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_247 :
    ltS210b_boxOk 4 ⟨30911, 30943, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_248 :
    ltS210b_boxOk 4 ⟨30943, 30975, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_249 :
    ltS210b_boxOk 4 ⟨30975, 31007, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_250 :
    ltS210b_boxOk 4 ⟨31007, 31039, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_251 :
    ltS210b_boxOk 4 ⟨31039, 31071, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_252 :
    ltS210b_boxOk 4 ⟨31071, 31103, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_253 :
    ltS210b_boxOk 4 ⟨31103, 31135, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_254 :
    ltS210b_boxOk 4 ⟨31135, 31167, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_255 :
    ltS210b_boxOk 4 ⟨31167, 31199, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_256 :
    ltS210b_boxOk 4 ⟨31199, 31231, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_257 :
    ltS210b_boxOk 4 ⟨31231, 31263, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_258 :
    ltS210b_boxOk 4 ⟨31263, 31295, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_259 :
    ltS210b_boxOk 4 ⟨31295, 31327, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_260 :
    ltS210b_boxOk 4 ⟨31327, 31359, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_261 :
    ltS210b_boxOk 4 ⟨31359, 31391, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_262 :
    ltS210b_boxOk 4 ⟨31391, 31423, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_263 :
    ltS210b_boxOk 4 ⟨31423, 31455, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_264 :
    ltS210b_boxOk 4 ⟨31455, 31487, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_265 :
    ltS210b_boxOk 4 ⟨31487, 31519, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_266 :
    ltS210b_boxOk 4 ⟨31519, 31551, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_267 :
    ltS210b_boxOk 4 ⟨31551, 31583, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_268 :
    ltS210b_boxOk 4 ⟨31583, 31615, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_269 :
    ltS210b_boxOk 4 ⟨31615, 31679, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_270 :
    ltS210b_boxOk 4 ⟨31679, 31743, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_271 :
    ltS210b_boxOk 4 ⟨31743, 31807, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_272 :
    ltS210b_boxOk 4 ⟨31807, 31871, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_273 :
    ltS210b_boxOk 4 ⟨31871, 31935, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_274 :
    ltS210b_boxOk 4 ⟨31935, 31999, 4096, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_275 :
    ltS210b_boxOk 4 ⟨31999, 32063, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_276 :
    ltS210b_boxOk 4 ⟨32063, 32127, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_277 :
    ltS210b_boxOk 4 ⟨32127, 32191, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_278 :
    ltS210b_boxOk 4 ⟨32191, 32255, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_279 :
    ltS210b_boxOk 4 ⟨32255, 32319, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_280 :
    ltS210b_boxOk 4 ⟨32319, 32383, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_281 :
    ltS210b_boxOk 4 ⟨32383, 32447, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_282 :
    ltS210b_boxOk 4 ⟨32447, 32511, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_283 :
    ltS210b_boxOk 4 ⟨32511, 32575, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_284 :
    ltS210b_boxOk 4 ⟨32575, 32639, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_285 :
    ltS210b_boxOk 4 ⟨32639, 32703, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_286 :
    ltS210b_boxOk 4 ⟨32703, 32767, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_287 :
    ltS210b_boxOk 4 ⟨32767, 32831, 4096, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_288 :
    ltS210b_boxOk 4 ⟨32831, 32895, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_289 :
    ltS210b_boxOk 4 ⟨32895, 32959, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_290 :
    ltS210b_boxOk 4 ⟨32959, 33023, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_291 :
    ltS210b_boxOk 4 ⟨33023, 33087, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_292 :
    ltS210b_boxOk 4 ⟨33087, 33151, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_293 :
    ltS210b_boxOk 4 ⟨33151, 33215, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_294 :
    ltS210b_boxOk 4 ⟨33215, 33279, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_295 :
    ltS210b_boxOk 4 ⟨33279, 33343, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_296 :
    ltS210b_boxOk 4 ⟨33343, 33407, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_297 :
    ltS210b_boxOk 4 ⟨33407, 33471, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_298 :
    ltS210b_boxOk 4 ⟨33471, 33535, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_299 :
    ltS210b_boxOk 4 ⟨33535, 33599, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_300 :
    ltS210b_boxOk 4 ⟨33599, 33663, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_301 :
    ltS210b_boxOk 4 ⟨33663, 33727, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_302 :
    ltS210b_boxOk 4 ⟨33727, 33791, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_303 :
    ltS210b_boxOk 4 ⟨33791, 33855, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_304 :
    ltS210b_boxOk 4 ⟨33855, 33919, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_305 :
    ltS210b_boxOk 4 ⟨33919, 33983, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_306 :
    ltS210b_boxOk 4 ⟨33983, 34047, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_307 :
    ltS210b_boxOk 4 ⟨34047, 34111, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_308 :
    ltS210b_boxOk 4 ⟨34111, 34175, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_309 :
    ltS210b_boxOk 4 ⟨34175, 34239, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_310 :
    ltS210b_boxOk 4 ⟨34239, 34303, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_311 :
    ltS210b_boxOk 4 ⟨34303, 34367, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_312 :
    ltS210b_boxOk 4 ⟨34367, 34431, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_313 :
    ltS210b_boxOk 4 ⟨34431, 34495, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_314 :
    ltS210b_boxOk 4 ⟨34495, 34623, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_315 :
    ltS210b_boxOk 4 ⟨34623, 34751, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_316 :
    ltS210b_boxOk 4 ⟨34751, 34879, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_317 :
    ltS210b_boxOk 4 ⟨34879, 35007, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_318 :
    ltS210b_boxOk 4 ⟨35007, 35135, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_319 :
    ltS210b_boxOk 4 ⟨35135, 35263, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_320 :
    ltS210b_boxOk 4 ⟨35263, 35391, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_321 :
    ltS210b_boxOk 4 ⟨35391, 35519, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_322 :
    ltS210b_boxOk 4 ⟨35519, 35647, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_323 :
    ltS210b_boxOk 4 ⟨35647, 35775, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_324 :
    ltS210b_boxOk 4 ⟨35775, 35903, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_325 :
    ltS210b_boxOk 4 ⟨35903, 36031, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_326 :
    ltS210b_boxOk 4 ⟨36031, 36159, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_327 :
    ltS210b_boxOk 4 ⟨36159, 36287, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_328 :
    ltS210b_boxOk 4 ⟨36287, 36415, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_329 :
    ltS210b_boxOk 4 ⟨36415, 36543, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_330 :
    ltS210b_boxOk 4 ⟨36543, 36671, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_331 :
    ltS210b_boxOk 4 ⟨36671, 36799, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_332 :
    ltS210b_boxOk 4 ⟨36799, 36927, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_333 :
    ltS210b_boxOk 4 ⟨36927, 37055, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_334 :
    ltS210b_boxOk 4 ⟨37055, 37183, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_335 :
    ltS210b_boxOk 4 ⟨37183, 37311, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_336 :
    ltS210b_boxOk 4 ⟨37311, 37439, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_337 :
    ltS210b_boxOk 4 ⟨37439, 37567, 4096, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_338 :
    ltS210b_boxOk 4 ⟨37567, 37695, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_339 :
    ltS210b_boxOk 4 ⟨37695, 37823, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_340 :
    ltS210b_boxOk 4 ⟨37823, 37951, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_341 :
    ltS210b_boxOk 4 ⟨37951, 38079, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_342 :
    ltS210b_boxOk 4 ⟨38079, 38207, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_343 :
    ltS210b_boxOk 4 ⟨38207, 38335, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_344 :
    ltS210b_boxOk 4 ⟨38335, 38463, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_345 :
    ltS210b_boxOk 4 ⟨38463, 38591, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_346 :
    ltS210b_boxOk 4 ⟨38591, 38719, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_347 :
    ltS210b_boxOk 4 ⟨38719, 38847, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_348 :
    ltS210b_boxOk 4 ⟨38847, 38975, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_349 :
    ltS210b_boxOk 4 ⟨38975, 39103, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_350 :
    ltS210b_boxOk 4 ⟨39103, 39231, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_351 :
    ltS210b_boxOk 4 ⟨39231, 39359, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_352 :
    ltS210b_boxOk 4 ⟨39359, 39487, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_353 :
    ltS210b_boxOk 4 ⟨39487, 39615, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_354 :
    ltS210b_boxOk 4 ⟨39615, 39743, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_355 :
    ltS210b_boxOk 4 ⟨39743, 39871, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_356 :
    ltS210b_boxOk 4 ⟨39871, 39999, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_357 :
    ltS210b_boxOk 4 ⟨39999, 40127, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_358 :
    ltS210b_boxOk 4 ⟨40127, 40255, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_359 :
    ltS210b_boxOk 4 ⟨40255, 40383, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_360 :
    ltS210b_boxOk 4 ⟨40383, 40511, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_361 :
    ltS210b_boxOk 4 ⟨40511, 40639, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_362 :
    ltS210b_boxOk 4 ⟨40639, 40767, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_363 :
    ltS210b_boxOk 4 ⟨40767, 40895, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_364 :
    ltS210b_boxOk 4 ⟨40895, 41023, 4096, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_365 :
    ltS210b_boxOk 4 ⟨41023, 41151, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_366 :
    ltS210b_boxOk 4 ⟨41151, 41279, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_367 :
    ltS210b_boxOk 4 ⟨41279, 41407, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_368 :
    ltS210b_boxOk 4 ⟨41407, 41535, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_369 :
    ltS210b_boxOk 4 ⟨41535, 41663, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_370 :
    ltS210b_boxOk 4 ⟨41663, 41791, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_371 :
    ltS210b_boxOk 4 ⟨41791, 41919, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_372 :
    ltS210b_boxOk 4 ⟨41919, 42047, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_373 :
    ltS210b_boxOk 4 ⟨42047, 42175, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_374 :
    ltS210b_boxOk 4 ⟨42175, 42303, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_375 :
    ltS210b_boxOk 4 ⟨42303, 42431, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_376 :
    ltS210b_boxOk 4 ⟨42431, 42559, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_377 :
    ltS210b_boxOk 4 ⟨42559, 42687, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_378 :
    ltS210b_boxOk 4 ⟨42687, 42815, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_379 :
    ltS210b_boxOk 4 ⟨42815, 42943, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_380 :
    ltS210b_boxOk 4 ⟨42943, 43071, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_381 :
    ltS210b_boxOk 4 ⟨43071, 43199, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_382 :
    ltS210b_boxOk 4 ⟨43199, 43327, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_383 :
    ltS210b_boxOk 4 ⟨43327, 43455, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_384 :
    ltS210b_boxOk 4 ⟨43455, 43583, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_385 :
    ltS210b_boxOk 4 ⟨43583, 43711, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_386 :
    ltS210b_boxOk 4 ⟨43711, 43839, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_387 :
    ltS210b_boxOk 4 ⟨43839, 43967, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_388 :
    ltS210b_boxOk 4 ⟨43967, 44095, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_389 :
    ltS210b_boxOk 4 ⟨44095, 44223, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_390 :
    ltS210b_boxOk 4 ⟨44223, 44351, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_391 :
    ltS210b_boxOk 4 ⟨44351, 44479, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_392 :
    ltS210b_boxOk 4 ⟨44479, 44607, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_393 :
    ltS210b_boxOk 4 ⟨44607, 44735, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_394 :
    ltS210b_boxOk 4 ⟨44735, 44863, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_395 :
    ltS210b_boxOk 4 ⟨44863, 44991, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_396 :
    ltS210b_boxOk 4 ⟨44991, 45119, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_397 :
    ltS210b_boxOk 4 ⟨45119, 45247, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_398 :
    ltS210b_boxOk 4 ⟨45247, 45375, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_399 :
    ltS210b_boxOk 4 ⟨45375, 45503, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_400 :
    ltS210b_boxOk 4 ⟨45503, 45631, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_401 :
    ltS210b_boxOk 4 ⟨45631, 45759, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_402 :
    ltS210b_boxOk 4 ⟨45759, 45887, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_403 :
    ltS210b_boxOk 4 ⟨45887, 46015, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_404 :
    ltS210b_boxOk 4 ⟨46015, 46143, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_405 :
    ltS210b_boxOk 4 ⟨46143, 46271, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_406 :
    ltS210b_boxOk 4 ⟨46271, 46399, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_407 :
    ltS210b_boxOk 4 ⟨46399, 46527, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_408 :
    ltS210b_boxOk 4 ⟨46527, 46655, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_409 :
    ltS210b_boxOk 4 ⟨46655, 46783, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_410 :
    ltS210b_boxOk 4 ⟨46783, 46911, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_411 :
    ltS210b_boxOk 4 ⟨46911, 47039, 4096, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_412 :
    ltS210b_boxOk 4 ⟨47039, 47167, 4096, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_413 :
    ltS210b_boxOk 4 ⟨47167, 47295, 4096, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_414 :
    ltS210b_boxOk 4 ⟨47295, 47551, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_415 :
    ltS210b_boxOk 4 ⟨47551, 47807, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_416 :
    ltS210b_boxOk 4 ⟨47807, 48063, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_417 :
    ltS210b_boxOk 4 ⟨48063, 48319, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_418 :
    ltS210b_boxOk 4 ⟨48319, 48575, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_419 :
    ltS210b_boxOk 4 ⟨48575, 48831, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_420 :
    ltS210b_boxOk 4 ⟨48831, 49087, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_421 :
    ltS210b_boxOk 4 ⟨49087, 49343, 4096, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_422 :
    ltS210b_boxOk 4 ⟨49343, 49599, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_423 :
    ltS210b_boxOk 4 ⟨49599, 49855, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_424 :
    ltS210b_boxOk 4 ⟨49855, 50111, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_425 :
    ltS210b_boxOk 4 ⟨50111, 50367, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_426 :
    ltS210b_boxOk 4 ⟨50367, 50623, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_427 :
    ltS210b_boxOk 4 ⟨50623, 50879, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_428 :
    ltS210b_boxOk 4 ⟨50879, 51135, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_429 :
    ltS210b_boxOk 4 ⟨51135, 51391, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_430 :
    ltS210b_boxOk 4 ⟨51391, 51647, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_431 :
    ltS210b_boxOk 4 ⟨51647, 51903, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_432 :
    ltS210b_boxOk 4 ⟨51903, 52159, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_433 :
    ltS210b_boxOk 4 ⟨52159, 52415, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_434 :
    ltS210b_boxOk 4 ⟨52415, 52671, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_435 :
    ltS210b_boxOk 4 ⟨52671, 52927, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_436 :
    ltS210b_boxOk 4 ⟨52927, 53183, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_437 :
    ltS210b_boxOk 4 ⟨53183, 53439, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_438 :
    ltS210b_boxOk 4 ⟨53439, 53695, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_439 :
    ltS210b_boxOk 4 ⟨53695, 53951, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_440 :
    ltS210b_boxOk 4 ⟨53951, 54207, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_441 :
    ltS210b_boxOk 4 ⟨54207, 54463, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_442 :
    ltS210b_boxOk 4 ⟨54463, 54719, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_443 :
    ltS210b_boxOk 4 ⟨54719, 54975, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_444 :
    ltS210b_boxOk 4 ⟨54975, 55487, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_445 :
    ltS210b_boxOk 4 ⟨55487, 55999, 4096, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_446 :
    ltS210b_boxOk 4 ⟨55999, 56511, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_447 :
    ltS210b_boxOk 4 ⟨56511, 57023, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_448 :
    ltS210b_boxOk 4 ⟨57023, 57535, 4096, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_449 :
    ltS210b_boxOk 4 ⟨57535, 58047, 4096, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_450 :
    ltS210b_boxOk 4 ⟨58047, 58559, 4096, 23, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_451 :
    ltS210b_boxOk 4 ⟨58559, 59071, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_452 :
    ltS210b_boxOk 4 ⟨59071, 59583, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_453 :
    ltS210b_boxOk 4 ⟨59583, 60095, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_454 :
    ltS210b_boxOk 4 ⟨60095, 60607, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_455 :
    ltS210b_boxOk 4 ⟨60607, 61119, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_456 :
    ltS210b_boxOk 4 ⟨61119, 61631, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_457 :
    ltS210b_boxOk 4 ⟨61631, 62143, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_458 :
    ltS210b_boxOk 4 ⟨62143, 62655, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_459 :
    ltS210b_boxOk 4 ⟨62655, 63167, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_460 :
    ltS210b_boxOk 4 ⟨63167, 63679, 4096, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_461 :
    ltS210b_boxOk 4 ⟨63679, 64191, 4096, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_462 :
    ltS210b_boxOk 4 ⟨64191, 64703, 4096, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_463 :
    ltS210b_boxOk 4 ⟨64703, 65215, 4096, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_464 :
    ltS210b_boxOk 4 ⟨65215, 65727, 4096, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_465 :
    ltS210b_boxOk 4 ⟨65727, 66239, 4096, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_466 :
    ltS210b_boxOk 4 ⟨66239, 66751, 4096, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_467 :
    ltS210b_boxOk 4 ⟨66751, 67263, 4096, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_468 :
    ltS210b_boxOk 4 ⟨67263, 67775, 4096, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_469 :
    ltS210b_boxOk 4 ⟨67775, 68799, 4096, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_470 :
    ltS210b_boxOk 4 ⟨68799, 69823, 4096, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_471 :
    ltS210b_boxOk 4 ⟨69823, 70847, 4096, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_472 :
    ltS210b_boxOk 4 ⟨70847, 71871, 4096, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_473 :
    ltS210b_boxOk 4 ⟨71871, 72895, 4096, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_474 :
    ltS210b_boxOk 4 ⟨72895, 73919, 4096, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_475 :
    ltS210b_boxOk 4 ⟨73919, 74943, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_476 :
    ltS210b_boxOk 4 ⟨74943, 75967, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_477 :
    ltS210b_boxOk 4 ⟨75967, 76991, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_478 :
    ltS210b_boxOk 4 ⟨76991, 78015, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_479 :
    ltS210b_boxOk 4 ⟨78015, 79039, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_480 :
    ltS210b_boxOk 4 ⟨79039, 80063, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_481 :
    ltS210b_boxOk 4 ⟨80063, 81087, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_482 :
    ltS210b_boxOk 4 ⟨81087, 82111, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_483 :
    ltS210b_boxOk 4 ⟨82111, 83135, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_484 :
    ltS210b_boxOk 4 ⟨83135, 84159, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_485 :
    ltS210b_boxOk 4 ⟨84159, 85183, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_486 :
    ltS210b_boxOk 4 ⟨85183, 86207, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_487 :
    ltS210b_boxOk 4 ⟨86207, 87231, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_488 :
    ltS210b_boxOk 4 ⟨87231, 88255, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_489 :
    ltS210b_boxOk 4 ⟨88255, 89279, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_490 :
    ltS210b_boxOk 4 ⟨89279, 90303, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_491 :
    ltS210b_boxOk 4 ⟨90303, 92351, 4096, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_492 :
    ltS210b_boxOk 4 ⟨92351, 94399, 4096, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_493 :
    ltS210b_boxOk 4 ⟨94399, 96447, 4096, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_494 :
    ltS210b_boxOk 4 ⟨96447, 98495, 4096, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_495 :
    ltS210b_boxOk 4 ⟨98495, 100543, 4096, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_496 :
    ltS210b_boxOk 4 ⟨100543, 102591, 4096, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_497 :
    ltS210b_boxOk 4 ⟨102591, 104639, 4096, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_498 :
    ltS210b_boxOk 4 ⟨104639, 106687, 4096, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_499 :
    ltS210b_boxOk 4 ⟨106687, 108735, 4096, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_500 :
    ltS210b_boxOk 4 ⟨108735, 110783, 4096, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_501 :
    ltS210b_boxOk 4 ⟨110783, 112831, 4096, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_502 :
    ltS210b_boxOk 4 ⟨112831, 114879, 4096, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_503 :
    ltS210b_boxOk 4 ⟨114879, 116927, 4096, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_504 :
    ltS210b_boxOk 4 ⟨116927, 118975, 4096, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_505 :
    ltS210b_boxOk 4 ⟨118975, 121023, 4096, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_506 :
    ltS210b_boxOk 4 ⟨121023, 123071, 4096, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_507 :
    ltS210b_boxOk 4 ⟨123071, 125119, 4096, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_508 :
    ltS210b_boxOk 4 ⟨125119, 127167, 4096, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_509 :
    ltS210b_boxOk 4 ⟨127167, 129215, 4096, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_510 :
    ltS210b_boxOk 4 ⟨129215, 131263, 4096, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_511 :
    ltS210b_boxOk 4 ⟨131263, 133311, 4096, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_512 :
    ltS210b_boxOk 4 ⟨133311, 135359, 4096, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_513 :
    ltS210b_boxOk 4 ⟨135359, 139455, 4096, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_514 :
    ltS210b_boxOk 4 ⟨139455, 143551, 4096, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_515 :
    ltS210b_boxOk 4 ⟨143551, 147647, 4096, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_516 :
    ltS210b_boxOk 4 ⟨147647, 151743, 4096, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_517 :
    ltS210b_boxOk 4 ⟨151743, 155839, 4096, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_518 :
    ltS210b_boxOk 4 ⟨155839, 159935, 4096, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_519 :
    ltS210b_boxOk 4 ⟨159935, 164031, 4096, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_520 :
    ltS210b_boxOk 4 ⟨164031, 168127, 4096, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_521 :
    ltS210b_boxOk 4 ⟨168127, 172223, 4096, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_522 :
    ltS210b_boxOk 4 ⟨172223, 176319, 4096, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_523 :
    ltS210b_boxOk 4 ⟨176319, 180415, 4096, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_524 :
    ltS210b_boxOk 4 ⟨180415, 184511, 4096, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_525 :
    ltS210b_boxOk 4 ⟨184511, 188607, 4096, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_526 :
    ltS210b_boxOk 4 ⟨188607, 192703, 4096, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_527 :
    ltS210b_boxOk 4 ⟨192703, 196799, 4096, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_528 :
    ltS210b_boxOk 4 ⟨196799, 200895, 4096, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_529 :
    ltS210b_boxOk 4 ⟨200895, 204991, 4096, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_530 :
    ltS210b_boxOk 4 ⟨204991, 209087, 4096, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_531 :
    ltS210b_boxOk 4 ⟨209087, 213183, 4096, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_532 :
    ltS210b_boxOk 4 ⟨213183, 217279, 4096, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_533 :
    ltS210b_boxOk 4 ⟨217279, 221375, 4096, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_534 :
    ltS210b_boxOk 4 ⟨221375, 229567, 4096, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_535 :
    ltS210b_boxOk 4 ⟨459134, 475327, 8192, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_536 :
    ltS210b_boxOk 4 ⟨475327, 491520, 8192, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      21919 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      5 1 (ltS210b_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_59 <|
  hr
private theorem ltS210b_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      27615 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      21919 4096 (ltS210b_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_119 <|
  hr
private theorem ltS210b_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      30079 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      27615 4096 (ltS210b_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_179 <|
  hr
private theorem ltS210b_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      30735 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      30079 4096 (ltS210b_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_239 <|
  hr
private theorem ltS210b_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      33599 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      30735 4096 (ltS210b_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_299 <|
  hr
private theorem ltS210b_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      40383 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      33599 4096 (ltS210b_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_359 <|
  hr
private theorem ltS210b_sp4_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      48831 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      40383 4096 (ltS210b_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_419 <|
  hr
private theorem ltS210b_sp4_ok_s7 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      79039 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      48831 4096 (ltS210b_sp4_boxes_c7 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_472 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_473 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_474 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_475 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_476 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_477 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_478 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_479 <|
  hr
private theorem ltS210b_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      79039 4096 ltS210b_sp4_boxes_c8 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_480 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_481 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_482 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_483 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_484 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_485 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_486 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_487 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_488 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_489 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_490 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_491 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_492 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_493 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_494 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_495 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_496 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_497 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_498 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_499 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_500 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_501 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_502 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_503 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_504 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_505 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_506 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_507 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_508 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_509 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_510 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_511 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_512 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_513 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_514 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_515 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_516 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_517 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_518 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_519 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_520 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_521 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_522 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_523 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_524 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_525 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_526 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_527 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_528 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_529 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_530 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_531 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_532 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_533 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_534 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_535 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp4_536 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210b_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      4 60 1
      5 1 ltS210b_sp4_boxes = true :=
  ltS210b_sp4_ok_s0 <|
  ltS210b_sp4_ok_s1 <|
  ltS210b_sp4_ok_s2 <|
  ltS210b_sp4_ok_s3 <|
  ltS210b_sp4_ok_s4 <|
  ltS210b_sp4_ok_s5 <|
  ltS210b_sp4_ok_s6 <|
  ltS210b_sp4_ok_s7 <|
  ltS210b_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
