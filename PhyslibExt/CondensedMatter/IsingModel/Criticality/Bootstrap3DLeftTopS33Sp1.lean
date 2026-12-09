/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Core

/-!
# Single Spin Chunk 1 for `[0.5089, 0.5090] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS33` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS33_sp4_0 :
    ltS33_boxOk 4 ⟨2560, 2561, 512, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_1 :
    ltS33_boxOk 4 ⟨2561, 2562, 512, 34, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_2 :
    ltS33_boxOk 4 ⟨5124, 5125, 1024, 34, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_3 :
    ltS33_boxOk 4 ⟨10250, 10251, 2048, 34, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_4 :
    ltS33_boxOk 4 ⟨20502, 20503, 4096, 34, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_5 :
    ltS33_boxOk 4 ⟨20503, 20504, 4096, 34, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_6 :
    ltS33_boxOk 4 ⟨10252, 10253, 2048, 34, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_7 :
    ltS33_boxOk 4 ⟨10253, 10255, 2048, 34, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_8 :
    ltS33_boxOk 4 ⟨10255, 10259, 2048, 34, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_9 :
    ltS33_boxOk 4 ⟨10259, 10263, 2048, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_10 :
    ltS33_boxOk 4 ⟨10263, 10271, 2048, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_11 :
    ltS33_boxOk 4 ⟨10271, 10279, 2048, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_12 :
    ltS33_boxOk 4 ⟨10279, 10295, 2048, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_13 :
    ltS33_boxOk 4 ⟨10295, 10311, 2048, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_14 :
    ltS33_boxOk 4 ⟨10311, 10327, 2048, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_15 :
    ltS33_boxOk 4 ⟨10327, 10359, 2048, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_16 :
    ltS33_boxOk 4 ⟨10359, 10391, 2048, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_17 :
    ltS33_boxOk 4 ⟨10391, 10423, 2048, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_18 :
    ltS33_boxOk 4 ⟨10423, 10455, 2048, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_19 :
    ltS33_boxOk 4 ⟨10455, 10487, 2048, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_20 :
    ltS33_boxOk 4 ⟨10487, 10551, 2048, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_21 :
    ltS33_boxOk 4 ⟨10551, 10615, 2048, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_22 :
    ltS33_boxOk 4 ⟨10615, 10679, 2048, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_23 :
    ltS33_boxOk 4 ⟨10679, 10743, 2048, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_24 :
    ltS33_boxOk 4 ⟨10743, 10807, 2048, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_25 :
    ltS33_boxOk 4 ⟨10807, 10871, 2048, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_26 :
    ltS33_boxOk 4 ⟨10871, 10935, 2048, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_27 :
    ltS33_boxOk 4 ⟨10935, 11063, 2048, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_28 :
    ltS33_boxOk 4 ⟨11063, 11191, 2048, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_29 :
    ltS33_boxOk 4 ⟨11191, 11319, 2048, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_30 :
    ltS33_boxOk 4 ⟨11319, 11447, 2048, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_31 :
    ltS33_boxOk 4 ⟨11447, 11575, 2048, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_32 :
    ltS33_boxOk 4 ⟨11575, 11703, 2048, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_33 :
    ltS33_boxOk 4 ⟨11703, 11831, 2048, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_34 :
    ltS33_boxOk 4 ⟨11831, 11959, 2048, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_35 :
    ltS33_boxOk 4 ⟨11959, 12087, 2048, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_36 :
    ltS33_boxOk 4 ⟨12087, 12215, 2048, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_37 :
    ltS33_boxOk 4 ⟨12215, 12343, 2048, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_38 :
    ltS33_boxOk 4 ⟨12343, 12471, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_39 :
    ltS33_boxOk 4 ⟨12471, 12599, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_40 :
    ltS33_boxOk 4 ⟨12599, 12727, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_41 :
    ltS33_boxOk 4 ⟨12727, 12855, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_42 :
    ltS33_boxOk 4 ⟨12855, 12983, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_43 :
    ltS33_boxOk 4 ⟨12983, 13111, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_44 :
    ltS33_boxOk 4 ⟨13111, 13239, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_45 :
    ltS33_boxOk 4 ⟨13239, 13367, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_46 :
    ltS33_boxOk 4 ⟨13367, 13495, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_47 :
    ltS33_boxOk 4 ⟨13495, 13623, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_48 :
    ltS33_boxOk 4 ⟨13623, 13751, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_49 :
    ltS33_boxOk 4 ⟨13751, 13879, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_50 :
    ltS33_boxOk 4 ⟨13879, 14007, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_51 :
    ltS33_boxOk 4 ⟨14007, 14135, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_52 :
    ltS33_boxOk 4 ⟨14135, 14263, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_53 :
    ltS33_boxOk 4 ⟨14263, 14391, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_54 :
    ltS33_boxOk 4 ⟨14391, 14455, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_55 :
    ltS33_boxOk 4 ⟨14455, 14519, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_56 :
    ltS33_boxOk 4 ⟨14519, 14583, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_57 :
    ltS33_boxOk 4 ⟨14583, 14647, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_58 :
    ltS33_boxOk 4 ⟨14647, 14711, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_59 :
    ltS33_boxOk 4 ⟨14711, 14775, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_60 :
    ltS33_boxOk 4 ⟨14775, 14839, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_61 :
    ltS33_boxOk 4 ⟨14839, 14903, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_62 :
    ltS33_boxOk 4 ⟨14903, 14967, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_63 :
    ltS33_boxOk 4 ⟨14967, 14999, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_64 :
    ltS33_boxOk 4 ⟨14999, 15031, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_65 :
    ltS33_boxOk 4 ⟨15031, 15063, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_66 :
    ltS33_boxOk 4 ⟨15063, 15095, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_67 :
    ltS33_boxOk 4 ⟨15095, 15127, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_68 :
    ltS33_boxOk 4 ⟨15127, 15143, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_69 :
    ltS33_boxOk 4 ⟨15143, 15159, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_70 :
    ltS33_boxOk 4 ⟨15159, 15175, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_71 :
    ltS33_boxOk 4 ⟨15175, 15183, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_72 :
    ltS33_boxOk 4 ⟨15183, 15191, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_73 :
    ltS33_boxOk 4 ⟨15191, 15199, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_74 :
    ltS33_boxOk 4 ⟨15199, 15207, 2048, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_75 :
    ltS33_boxOk 4 ⟨15207, 15215, 2048, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_76 :
    ltS33_boxOk 4 ⟨15215, 15223, 2048, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_77 :
    ltS33_boxOk 4 ⟨15223, 15231, 2048, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_78 :
    ltS33_boxOk 4 ⟨15231, 15239, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_79 :
    ltS33_boxOk 4 ⟨15239, 15247, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_80 :
    ltS33_boxOk 4 ⟨15247, 15263, 2048, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_81 :
    ltS33_boxOk 4 ⟨15263, 15279, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_82 :
    ltS33_boxOk 4 ⟨15279, 15295, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_83 :
    ltS33_boxOk 4 ⟨15295, 15327, 2048, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_84 :
    ltS33_boxOk 4 ⟨15327, 15359, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_85 :
    ltS33_boxOk 4 ⟨15359, 15391, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_86 :
    ltS33_boxOk 4 ⟨15391, 15423, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_87 :
    ltS33_boxOk 4 ⟨15423, 15455, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_88 :
    ltS33_boxOk 4 ⟨15455, 15519, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_89 :
    ltS33_boxOk 4 ⟨15519, 15583, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_90 :
    ltS33_boxOk 4 ⟨15583, 15647, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_91 :
    ltS33_boxOk 4 ⟨15647, 15711, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_92 :
    ltS33_boxOk 4 ⟨15711, 15775, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_93 :
    ltS33_boxOk 4 ⟨15775, 15839, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_94 :
    ltS33_boxOk 4 ⟨15839, 15967, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_95 :
    ltS33_boxOk 4 ⟨15967, 16095, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_96 :
    ltS33_boxOk 4 ⟨16095, 16223, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_97 :
    ltS33_boxOk 4 ⟨16223, 16351, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_98 :
    ltS33_boxOk 4 ⟨16351, 16479, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_99 :
    ltS33_boxOk 4 ⟨16479, 16607, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_100 :
    ltS33_boxOk 4 ⟨16607, 16735, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_101 :
    ltS33_boxOk 4 ⟨16735, 16863, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_102 :
    ltS33_boxOk 4 ⟨16863, 17119, 2048, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_103 :
    ltS33_boxOk 4 ⟨17119, 17375, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_104 :
    ltS33_boxOk 4 ⟨17375, 17631, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_105 :
    ltS33_boxOk 4 ⟨17631, 17887, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_106 :
    ltS33_boxOk 4 ⟨17887, 18143, 2048, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_107 :
    ltS33_boxOk 4 ⟨18143, 18399, 2048, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_108 :
    ltS33_boxOk 4 ⟨18399, 18655, 2048, 32, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_109 :
    ltS33_boxOk 4 ⟨18655, 18911, 2048, 32, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_110 :
    ltS33_boxOk 4 ⟨18911, 19167, 2048, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_111 :
    ltS33_boxOk 4 ⟨19167, 19679, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_112 :
    ltS33_boxOk 4 ⟨19679, 20191, 2048, 32, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_113 :
    ltS33_boxOk 4 ⟨20191, 20703, 2048, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_114 :
    ltS33_boxOk 4 ⟨20703, 21215, 2048, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_115 :
    ltS33_boxOk 4 ⟨21215, 21727, 2048, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_116 :
    ltS33_boxOk 4 ⟨21727, 22239, 2048, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_117 :
    ltS33_boxOk 4 ⟨22239, 22751, 2048, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_118 :
    ltS33_boxOk 4 ⟨22751, 23263, 2048, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_119 :
    ltS33_boxOk 4 ⟨23263, 23775, 2048, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_120 :
    ltS33_boxOk 4 ⟨23775, 24287, 2048, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_121 :
    ltS33_boxOk 4 ⟨24287, 25311, 2048, 31, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_122 :
    ltS33_boxOk 4 ⟨25311, 26335, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_123 :
    ltS33_boxOk 4 ⟨26335, 27359, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_124 :
    ltS33_boxOk 4 ⟨27359, 28383, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_125 :
    ltS33_boxOk 4 ⟨28383, 29407, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_126 :
    ltS33_boxOk 4 ⟨29407, 30431, 2048, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_127 :
    ltS33_boxOk 4 ⟨30431, 31455, 2048, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_128 :
    ltS33_boxOk 4 ⟨31455, 32479, 2048, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_129 :
    ltS33_boxOk 4 ⟨32479, 33503, 2048, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_130 :
    ltS33_boxOk 4 ⟨33503, 34527, 2048, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_131 :
    ltS33_boxOk 4 ⟨34527, 35551, 2048, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_132 :
    ltS33_boxOk 4 ⟨35551, 36575, 2048, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_133 :
    ltS33_boxOk 4 ⟨36575, 38623, 2048, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_134 :
    ltS33_boxOk 4 ⟨38623, 40671, 2048, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_135 :
    ltS33_boxOk 4 ⟨40671, 42719, 2048, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_136 :
    ltS33_boxOk 4 ⟨42719, 44767, 2048, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_137 :
    ltS33_boxOk 4 ⟨44767, 46815, 2048, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_138 :
    ltS33_boxOk 4 ⟨46815, 48863, 2048, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_139 :
    ltS33_boxOk 4 ⟨48863, 50911, 2048, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_140 :
    ltS33_boxOk 4 ⟨50911, 52959, 2048, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_141 :
    ltS33_boxOk 4 ⟨52959, 55007, 2048, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_142 :
    ltS33_boxOk 4 ⟨55007, 57055, 2048, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_143 :
    ltS33_boxOk 4 ⟨57055, 59103, 2048, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_144 :
    ltS33_boxOk 4 ⟨59103, 61151, 2048, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_145 :
    ltS33_boxOk 4 ⟨61151, 63199, 2048, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_146 :
    ltS33_boxOk 4 ⟨63199, 67295, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_147 :
    ltS33_boxOk 4 ⟨67295, 71391, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_148 :
    ltS33_boxOk 4 ⟨71391, 75487, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_149 :
    ltS33_boxOk 4 ⟨75487, 79583, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_150 :
    ltS33_boxOk 4 ⟨79583, 83679, 2048, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_151 :
    ltS33_boxOk 4 ⟨83679, 87775, 2048, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_152 :
    ltS33_boxOk 4 ⟨87775, 91871, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_153 :
    ltS33_boxOk 4 ⟨91871, 95967, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_154 :
    ltS33_boxOk 4 ⟨95967, 100063, 2048, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_155 :
    ltS33_boxOk 4 ⟨100063, 104159, 2048, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_156 :
    ltS33_boxOk 4 ⟨104159, 108255, 2048, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_157 :
    ltS33_boxOk 4 ⟨108255, 112351, 2048, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_158 :
    ltS33_boxOk 4 ⟨112351, 116447, 2048, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_159 :
    ltS33_boxOk 4 ⟨116447, 124639, 2048, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_160 :
    ltS33_boxOk 4 ⟨124639, 132831, 2048, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_161 :
    ltS33_boxOk 4 ⟨265662, 280287, 4096, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_162 :
    ltS33_boxOk 4 ⟨280287, 294912, 4096, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      4 72 1
      14775 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      4 72 1
      5 1 (ltS33_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_59 <|
  hr
private theorem ltS33_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      4 72 1
      23775 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      4 72 1
      14775 2048 (ltS33_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_119 <|
  hr
private theorem ltS33_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      4 72 1
      23775 2048 ltS33_sp4_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp4_162 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS33_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      4 72 1
      5 1 ltS33_sp4_boxes = true :=
  ltS33_sp4_ok_s0 <|
  ltS33_sp4_ok_s1 <|
  ltS33_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
