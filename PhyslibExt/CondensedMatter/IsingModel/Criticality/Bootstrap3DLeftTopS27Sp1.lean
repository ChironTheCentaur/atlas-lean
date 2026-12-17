/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS27Core

/-!
# Single Spin Chunk 1 for `[0.505550, 0.505700] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS27` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS27_sp4_0 :
    ltS27_boxOk 4 ⟨5120, 5121, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_1 :
    ltS27_boxOk 4 ⟨5121, 5122, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_2 :
    ltS27_boxOk 4 ⟨5122, 5123, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_3 :
    ltS27_boxOk 4 ⟨5123, 5124, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_4 :
    ltS27_boxOk 4 ⟨5124, 5125, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_5 :
    ltS27_boxOk 4 ⟨10250, 10251, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_6 :
    ltS27_boxOk 4 ⟨10251, 10252, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_7 :
    ltS27_boxOk 4 ⟨10252, 10253, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_8 :
    ltS27_boxOk 4 ⟨10253, 10254, 2048, 28, 12, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_9 :
    ltS27_boxOk 4 ⟨20508, 20509, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_10 :
    ltS27_boxOk 4 ⟨20509, 20510, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_11 :
    ltS27_boxOk 4 ⟨20510, 20511, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_12 :
    ltS27_boxOk 4 ⟨20511, 20512, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_13 :
    ltS27_boxOk 4 ⟨10256, 10257, 2048, 28, 12, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_14 :
    ltS27_boxOk 4 ⟨10257, 10258, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_15 :
    ltS27_boxOk 4 ⟨10258, 10259, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_16 :
    ltS27_boxOk 4 ⟨10259, 10261, 2048, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_17 :
    ltS27_boxOk 4 ⟨10261, 10263, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_18 :
    ltS27_boxOk 4 ⟨10263, 10265, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_19 :
    ltS27_boxOk 4 ⟨10265, 10267, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_20 :
    ltS27_boxOk 4 ⟨10267, 10271, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_21 :
    ltS27_boxOk 4 ⟨10271, 10275, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_22 :
    ltS27_boxOk 4 ⟨10275, 10279, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_23 :
    ltS27_boxOk 4 ⟨10279, 10283, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_24 :
    ltS27_boxOk 4 ⟨10283, 10287, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_25 :
    ltS27_boxOk 4 ⟨10287, 10295, 2048, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_26 :
    ltS27_boxOk 4 ⟨10295, 10303, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_27 :
    ltS27_boxOk 4 ⟨10303, 10311, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_28 :
    ltS27_boxOk 4 ⟨10311, 10319, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_29 :
    ltS27_boxOk 4 ⟨10319, 10327, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_30 :
    ltS27_boxOk 4 ⟨10327, 10335, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_31 :
    ltS27_boxOk 4 ⟨10335, 10343, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_32 :
    ltS27_boxOk 4 ⟨10343, 10351, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_33 :
    ltS27_boxOk 4 ⟨10351, 10367, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_34 :
    ltS27_boxOk 4 ⟨10367, 10383, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_35 :
    ltS27_boxOk 4 ⟨10383, 10399, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_36 :
    ltS27_boxOk 4 ⟨10399, 10415, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_37 :
    ltS27_boxOk 4 ⟨10415, 10431, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_38 :
    ltS27_boxOk 4 ⟨10431, 10447, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_39 :
    ltS27_boxOk 4 ⟨10447, 10463, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_40 :
    ltS27_boxOk 4 ⟨10463, 10479, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_41 :
    ltS27_boxOk 4 ⟨10479, 10495, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_42 :
    ltS27_boxOk 4 ⟨10495, 10511, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_43 :
    ltS27_boxOk 4 ⟨10511, 10527, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_44 :
    ltS27_boxOk 4 ⟨10527, 10543, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_45 :
    ltS27_boxOk 4 ⟨10543, 10575, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_46 :
    ltS27_boxOk 4 ⟨10575, 10607, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_47 :
    ltS27_boxOk 4 ⟨10607, 10639, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_48 :
    ltS27_boxOk 4 ⟨10639, 10671, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_49 :
    ltS27_boxOk 4 ⟨10671, 10703, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_50 :
    ltS27_boxOk 4 ⟨10703, 10735, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_51 :
    ltS27_boxOk 4 ⟨10735, 10767, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_52 :
    ltS27_boxOk 4 ⟨10767, 10799, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_53 :
    ltS27_boxOk 4 ⟨10799, 10831, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_54 :
    ltS27_boxOk 4 ⟨10831, 10863, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_55 :
    ltS27_boxOk 4 ⟨10863, 10895, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_56 :
    ltS27_boxOk 4 ⟨10895, 10927, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_57 :
    ltS27_boxOk 4 ⟨10927, 10959, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_58 :
    ltS27_boxOk 4 ⟨10959, 10991, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_59 :
    ltS27_boxOk 4 ⟨10991, 11023, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_60 :
    ltS27_boxOk 4 ⟨11023, 11055, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_61 :
    ltS27_boxOk 4 ⟨11055, 11087, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_62 :
    ltS27_boxOk 4 ⟨11087, 11119, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_63 :
    ltS27_boxOk 4 ⟨11119, 11151, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_64 :
    ltS27_boxOk 4 ⟨11151, 11183, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_65 :
    ltS27_boxOk 4 ⟨11183, 11215, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_66 :
    ltS27_boxOk 4 ⟨11215, 11247, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_67 :
    ltS27_boxOk 4 ⟨11247, 11279, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_68 :
    ltS27_boxOk 4 ⟨11279, 11311, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_69 :
    ltS27_boxOk 4 ⟨11311, 11343, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_70 :
    ltS27_boxOk 4 ⟨11343, 11407, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_71 :
    ltS27_boxOk 4 ⟨11407, 11471, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_72 :
    ltS27_boxOk 4 ⟨11471, 11535, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_73 :
    ltS27_boxOk 4 ⟨11535, 11599, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_74 :
    ltS27_boxOk 4 ⟨11599, 11663, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_75 :
    ltS27_boxOk 4 ⟨11663, 11727, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_76 :
    ltS27_boxOk 4 ⟨11727, 11791, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_77 :
    ltS27_boxOk 4 ⟨11791, 11855, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_78 :
    ltS27_boxOk 4 ⟨11855, 11919, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_79 :
    ltS27_boxOk 4 ⟨11919, 11983, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_80 :
    ltS27_boxOk 4 ⟨11983, 12047, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_81 :
    ltS27_boxOk 4 ⟨12047, 12111, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_82 :
    ltS27_boxOk 4 ⟨12111, 12175, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_83 :
    ltS27_boxOk 4 ⟨12175, 12239, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_84 :
    ltS27_boxOk 4 ⟨12239, 12303, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_85 :
    ltS27_boxOk 4 ⟨12303, 12367, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_86 :
    ltS27_boxOk 4 ⟨12367, 12431, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_87 :
    ltS27_boxOk 4 ⟨12431, 12495, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_88 :
    ltS27_boxOk 4 ⟨12495, 12559, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_89 :
    ltS27_boxOk 4 ⟨12559, 12623, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_90 :
    ltS27_boxOk 4 ⟨12623, 12687, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_91 :
    ltS27_boxOk 4 ⟨12687, 12751, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_92 :
    ltS27_boxOk 4 ⟨12751, 12815, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_93 :
    ltS27_boxOk 4 ⟨12815, 12879, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_94 :
    ltS27_boxOk 4 ⟨12879, 12943, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_95 :
    ltS27_boxOk 4 ⟨12943, 13007, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_96 :
    ltS27_boxOk 4 ⟨13007, 13071, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_97 :
    ltS27_boxOk 4 ⟨13071, 13135, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_98 :
    ltS27_boxOk 4 ⟨13135, 13199, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_99 :
    ltS27_boxOk 4 ⟨13199, 13231, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_100 :
    ltS27_boxOk 4 ⟨13231, 13263, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_101 :
    ltS27_boxOk 4 ⟨13263, 13295, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_102 :
    ltS27_boxOk 4 ⟨13295, 13327, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_103 :
    ltS27_boxOk 4 ⟨13327, 13359, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_104 :
    ltS27_boxOk 4 ⟨13359, 13391, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_105 :
    ltS27_boxOk 4 ⟨13391, 13423, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_106 :
    ltS27_boxOk 4 ⟨13423, 13455, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_107 :
    ltS27_boxOk 4 ⟨13455, 13487, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_108 :
    ltS27_boxOk 4 ⟨13487, 13519, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_109 :
    ltS27_boxOk 4 ⟨13519, 13551, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_110 :
    ltS27_boxOk 4 ⟨13551, 13583, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_111 :
    ltS27_boxOk 4 ⟨13583, 13615, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_112 :
    ltS27_boxOk 4 ⟨13615, 13647, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_113 :
    ltS27_boxOk 4 ⟨13647, 13679, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_114 :
    ltS27_boxOk 4 ⟨13679, 13711, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_115 :
    ltS27_boxOk 4 ⟨13711, 13743, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_116 :
    ltS27_boxOk 4 ⟨13743, 13775, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_117 :
    ltS27_boxOk 4 ⟨13775, 13807, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_118 :
    ltS27_boxOk 4 ⟨13807, 13839, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_119 :
    ltS27_boxOk 4 ⟨13839, 13871, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_120 :
    ltS27_boxOk 4 ⟨13871, 13903, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_121 :
    ltS27_boxOk 4 ⟨13903, 13935, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_122 :
    ltS27_boxOk 4 ⟨13935, 13967, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_123 :
    ltS27_boxOk 4 ⟨13967, 13999, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_124 :
    ltS27_boxOk 4 ⟨13999, 14031, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_125 :
    ltS27_boxOk 4 ⟨14031, 14063, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_126 :
    ltS27_boxOk 4 ⟨14063, 14095, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_127 :
    ltS27_boxOk 4 ⟨14095, 14127, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_128 :
    ltS27_boxOk 4 ⟨14127, 14159, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_129 :
    ltS27_boxOk 4 ⟨14159, 14191, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_130 :
    ltS27_boxOk 4 ⟨14191, 14223, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_131 :
    ltS27_boxOk 4 ⟨14223, 14255, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_132 :
    ltS27_boxOk 4 ⟨14255, 14287, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_133 :
    ltS27_boxOk 4 ⟨14287, 14319, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_134 :
    ltS27_boxOk 4 ⟨14319, 14351, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_135 :
    ltS27_boxOk 4 ⟨14351, 14383, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_136 :
    ltS27_boxOk 4 ⟨14383, 14415, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_137 :
    ltS27_boxOk 4 ⟨14415, 14447, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_138 :
    ltS27_boxOk 4 ⟨14447, 14479, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_139 :
    ltS27_boxOk 4 ⟨14479, 14511, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_140 :
    ltS27_boxOk 4 ⟨14511, 14543, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_141 :
    ltS27_boxOk 4 ⟨14543, 14559, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_142 :
    ltS27_boxOk 4 ⟨14559, 14575, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_143 :
    ltS27_boxOk 4 ⟨14575, 14591, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_144 :
    ltS27_boxOk 4 ⟨14591, 14607, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_145 :
    ltS27_boxOk 4 ⟨14607, 14623, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_146 :
    ltS27_boxOk 4 ⟨14623, 14639, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_147 :
    ltS27_boxOk 4 ⟨14639, 14655, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_148 :
    ltS27_boxOk 4 ⟨14655, 14671, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_149 :
    ltS27_boxOk 4 ⟨14671, 14687, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_150 :
    ltS27_boxOk 4 ⟨14687, 14703, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_151 :
    ltS27_boxOk 4 ⟨14703, 14719, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_152 :
    ltS27_boxOk 4 ⟨14719, 14735, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_153 :
    ltS27_boxOk 4 ⟨14735, 14751, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_154 :
    ltS27_boxOk 4 ⟨14751, 14767, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_155 :
    ltS27_boxOk 4 ⟨14767, 14783, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_156 :
    ltS27_boxOk 4 ⟨14783, 14799, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_157 :
    ltS27_boxOk 4 ⟨14799, 14815, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_158 :
    ltS27_boxOk 4 ⟨14815, 14831, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_159 :
    ltS27_boxOk 4 ⟨14831, 14847, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_160 :
    ltS27_boxOk 4 ⟨14847, 14863, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_161 :
    ltS27_boxOk 4 ⟨14863, 14879, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_162 :
    ltS27_boxOk 4 ⟨14879, 14895, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_163 :
    ltS27_boxOk 4 ⟨14895, 14911, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_164 :
    ltS27_boxOk 4 ⟨14911, 14927, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_165 :
    ltS27_boxOk 4 ⟨14927, 14943, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_166 :
    ltS27_boxOk 4 ⟨14943, 14959, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_167 :
    ltS27_boxOk 4 ⟨14959, 14967, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_168 :
    ltS27_boxOk 4 ⟨14967, 14975, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_169 :
    ltS27_boxOk 4 ⟨14975, 14983, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_170 :
    ltS27_boxOk 4 ⟨14983, 14991, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_171 :
    ltS27_boxOk 4 ⟨14991, 14999, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_172 :
    ltS27_boxOk 4 ⟨14999, 15007, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_173 :
    ltS27_boxOk 4 ⟨15007, 15015, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_174 :
    ltS27_boxOk 4 ⟨15015, 15023, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_175 :
    ltS27_boxOk 4 ⟨15023, 15031, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_176 :
    ltS27_boxOk 4 ⟨15031, 15039, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_177 :
    ltS27_boxOk 4 ⟨15039, 15047, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_178 :
    ltS27_boxOk 4 ⟨15047, 15055, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_179 :
    ltS27_boxOk 4 ⟨15055, 15063, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_180 :
    ltS27_boxOk 4 ⟨15063, 15071, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_181 :
    ltS27_boxOk 4 ⟨15071, 15079, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_182 :
    ltS27_boxOk 4 ⟨15079, 15087, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_183 :
    ltS27_boxOk 4 ⟨15087, 15095, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_184 :
    ltS27_boxOk 4 ⟨15095, 15103, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_185 :
    ltS27_boxOk 4 ⟨15103, 15111, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_186 :
    ltS27_boxOk 4 ⟨15111, 15119, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_187 :
    ltS27_boxOk 4 ⟨15119, 15127, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_188 :
    ltS27_boxOk 4 ⟨15127, 15135, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_189 :
    ltS27_boxOk 4 ⟨15135, 15143, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_190 :
    ltS27_boxOk 4 ⟨15143, 15151, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_191 :
    ltS27_boxOk 4 ⟨15151, 15159, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_192 :
    ltS27_boxOk 4 ⟨15159, 15167, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_193 :
    ltS27_boxOk 4 ⟨15167, 15175, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_194 :
    ltS27_boxOk 4 ⟨15175, 15183, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_195 :
    ltS27_boxOk 4 ⟨15183, 15191, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_196 :
    ltS27_boxOk 4 ⟨15191, 15199, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_197 :
    ltS27_boxOk 4 ⟨15199, 15207, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_198 :
    ltS27_boxOk 4 ⟨15207, 15215, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_199 :
    ltS27_boxOk 4 ⟨15215, 15223, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_200 :
    ltS27_boxOk 4 ⟨15223, 15231, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_201 :
    ltS27_boxOk 4 ⟨15231, 15239, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_202 :
    ltS27_boxOk 4 ⟨15239, 15247, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_203 :
    ltS27_boxOk 4 ⟨15247, 15255, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_204 :
    ltS27_boxOk 4 ⟨15255, 15263, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_205 :
    ltS27_boxOk 4 ⟨15263, 15271, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_206 :
    ltS27_boxOk 4 ⟨15271, 15279, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_207 :
    ltS27_boxOk 4 ⟨15279, 15287, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_208 :
    ltS27_boxOk 4 ⟨15287, 15295, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_209 :
    ltS27_boxOk 4 ⟨15295, 15303, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_210 :
    ltS27_boxOk 4 ⟨15303, 15311, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_211 :
    ltS27_boxOk 4 ⟨15311, 15319, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_212 :
    ltS27_boxOk 4 ⟨15319, 15327, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_213 :
    ltS27_boxOk 4 ⟨15327, 15335, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_214 :
    ltS27_boxOk 4 ⟨15335, 15343, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_215 :
    ltS27_boxOk 4 ⟨15343, 15351, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_216 :
    ltS27_boxOk 4 ⟨15351, 15359, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_217 :
    ltS27_boxOk 4 ⟨15359, 15367, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_218 :
    ltS27_boxOk 4 ⟨15367, 15383, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_219 :
    ltS27_boxOk 4 ⟨15383, 15399, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_220 :
    ltS27_boxOk 4 ⟨15399, 15415, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_221 :
    ltS27_boxOk 4 ⟨15415, 15431, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_222 :
    ltS27_boxOk 4 ⟨15431, 15447, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_223 :
    ltS27_boxOk 4 ⟨15447, 15463, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_224 :
    ltS27_boxOk 4 ⟨15463, 15479, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_225 :
    ltS27_boxOk 4 ⟨15479, 15495, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_226 :
    ltS27_boxOk 4 ⟨15495, 15511, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_227 :
    ltS27_boxOk 4 ⟨15511, 15527, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_228 :
    ltS27_boxOk 4 ⟨15527, 15543, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_229 :
    ltS27_boxOk 4 ⟨15543, 15559, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_230 :
    ltS27_boxOk 4 ⟨15559, 15575, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_231 :
    ltS27_boxOk 4 ⟨15575, 15591, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_232 :
    ltS27_boxOk 4 ⟨15591, 15607, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_233 :
    ltS27_boxOk 4 ⟨15607, 15623, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_234 :
    ltS27_boxOk 4 ⟨15623, 15639, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_235 :
    ltS27_boxOk 4 ⟨15639, 15655, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_236 :
    ltS27_boxOk 4 ⟨15655, 15671, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_237 :
    ltS27_boxOk 4 ⟨15671, 15687, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_238 :
    ltS27_boxOk 4 ⟨15687, 15703, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_239 :
    ltS27_boxOk 4 ⟨15703, 15719, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_240 :
    ltS27_boxOk 4 ⟨15719, 15735, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_241 :
    ltS27_boxOk 4 ⟨15735, 15751, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_242 :
    ltS27_boxOk 4 ⟨15751, 15767, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_243 :
    ltS27_boxOk 4 ⟨15767, 15783, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_244 :
    ltS27_boxOk 4 ⟨15783, 15799, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_245 :
    ltS27_boxOk 4 ⟨15799, 15831, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_246 :
    ltS27_boxOk 4 ⟨15831, 15863, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_247 :
    ltS27_boxOk 4 ⟨15863, 15895, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_248 :
    ltS27_boxOk 4 ⟨15895, 15927, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_249 :
    ltS27_boxOk 4 ⟨15927, 15959, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_250 :
    ltS27_boxOk 4 ⟨15959, 15991, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_251 :
    ltS27_boxOk 4 ⟨15991, 16023, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_252 :
    ltS27_boxOk 4 ⟨16023, 16055, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_253 :
    ltS27_boxOk 4 ⟨16055, 16087, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_254 :
    ltS27_boxOk 4 ⟨16087, 16119, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_255 :
    ltS27_boxOk 4 ⟨16119, 16151, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_256 :
    ltS27_boxOk 4 ⟨16151, 16183, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_257 :
    ltS27_boxOk 4 ⟨16183, 16215, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_258 :
    ltS27_boxOk 4 ⟨16215, 16247, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_259 :
    ltS27_boxOk 4 ⟨16247, 16279, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_260 :
    ltS27_boxOk 4 ⟨16279, 16311, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_261 :
    ltS27_boxOk 4 ⟨16311, 16343, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_262 :
    ltS27_boxOk 4 ⟨16343, 16375, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_263 :
    ltS27_boxOk 4 ⟨16375, 16407, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_264 :
    ltS27_boxOk 4 ⟨16407, 16439, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_265 :
    ltS27_boxOk 4 ⟨16439, 16471, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_266 :
    ltS27_boxOk 4 ⟨16471, 16503, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_267 :
    ltS27_boxOk 4 ⟨16503, 16535, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_268 :
    ltS27_boxOk 4 ⟨16535, 16567, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_269 :
    ltS27_boxOk 4 ⟨16567, 16599, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_270 :
    ltS27_boxOk 4 ⟨16599, 16631, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_271 :
    ltS27_boxOk 4 ⟨16631, 16663, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_272 :
    ltS27_boxOk 4 ⟨16663, 16695, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_273 :
    ltS27_boxOk 4 ⟨16695, 16727, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_274 :
    ltS27_boxOk 4 ⟨16727, 16759, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_275 :
    ltS27_boxOk 4 ⟨16759, 16791, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_276 :
    ltS27_boxOk 4 ⟨16791, 16823, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_277 :
    ltS27_boxOk 4 ⟨16823, 16855, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_278 :
    ltS27_boxOk 4 ⟨16855, 16887, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_279 :
    ltS27_boxOk 4 ⟨16887, 16919, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_280 :
    ltS27_boxOk 4 ⟨16919, 16951, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_281 :
    ltS27_boxOk 4 ⟨16951, 16983, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_282 :
    ltS27_boxOk 4 ⟨16983, 17015, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_283 :
    ltS27_boxOk 4 ⟨17015, 17047, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_284 :
    ltS27_boxOk 4 ⟨17047, 17079, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_285 :
    ltS27_boxOk 4 ⟨17079, 17111, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_286 :
    ltS27_boxOk 4 ⟨17111, 17143, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_287 :
    ltS27_boxOk 4 ⟨17143, 17175, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_288 :
    ltS27_boxOk 4 ⟨17175, 17207, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_289 :
    ltS27_boxOk 4 ⟨17207, 17239, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_290 :
    ltS27_boxOk 4 ⟨17239, 17303, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_291 :
    ltS27_boxOk 4 ⟨17303, 17367, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_292 :
    ltS27_boxOk 4 ⟨17367, 17431, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_293 :
    ltS27_boxOk 4 ⟨17431, 17495, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_294 :
    ltS27_boxOk 4 ⟨17495, 17559, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_295 :
    ltS27_boxOk 4 ⟨17559, 17623, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_296 :
    ltS27_boxOk 4 ⟨17623, 17687, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_297 :
    ltS27_boxOk 4 ⟨17687, 17751, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_298 :
    ltS27_boxOk 4 ⟨17751, 17815, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_299 :
    ltS27_boxOk 4 ⟨17815, 17879, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_300 :
    ltS27_boxOk 4 ⟨17879, 17943, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_301 :
    ltS27_boxOk 4 ⟨17943, 18007, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_302 :
    ltS27_boxOk 4 ⟨18007, 18071, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_303 :
    ltS27_boxOk 4 ⟨18071, 18135, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_304 :
    ltS27_boxOk 4 ⟨18135, 18199, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_305 :
    ltS27_boxOk 4 ⟨18199, 18263, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_306 :
    ltS27_boxOk 4 ⟨18263, 18327, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_307 :
    ltS27_boxOk 4 ⟨18327, 18391, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_308 :
    ltS27_boxOk 4 ⟨18391, 18455, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_309 :
    ltS27_boxOk 4 ⟨18455, 18519, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_310 :
    ltS27_boxOk 4 ⟨18519, 18583, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_311 :
    ltS27_boxOk 4 ⟨18583, 18647, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_312 :
    ltS27_boxOk 4 ⟨18647, 18711, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_313 :
    ltS27_boxOk 4 ⟨18711, 18775, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_314 :
    ltS27_boxOk 4 ⟨18775, 18839, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_315 :
    ltS27_boxOk 4 ⟨18839, 18903, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_316 :
    ltS27_boxOk 4 ⟨18903, 18967, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_317 :
    ltS27_boxOk 4 ⟨18967, 19031, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_318 :
    ltS27_boxOk 4 ⟨19031, 19095, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_319 :
    ltS27_boxOk 4 ⟨19095, 19159, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_320 :
    ltS27_boxOk 4 ⟨19159, 19223, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_321 :
    ltS27_boxOk 4 ⟨19223, 19287, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_322 :
    ltS27_boxOk 4 ⟨19287, 19351, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_323 :
    ltS27_boxOk 4 ⟨19351, 19415, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_324 :
    ltS27_boxOk 4 ⟨19415, 19479, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_325 :
    ltS27_boxOk 4 ⟨19479, 19543, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_326 :
    ltS27_boxOk 4 ⟨19543, 19607, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_327 :
    ltS27_boxOk 4 ⟨19607, 19671, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_328 :
    ltS27_boxOk 4 ⟨19671, 19735, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_329 :
    ltS27_boxOk 4 ⟨19735, 19799, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_330 :
    ltS27_boxOk 4 ⟨19799, 19863, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_331 :
    ltS27_boxOk 4 ⟨19863, 19927, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_332 :
    ltS27_boxOk 4 ⟨19927, 19991, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_333 :
    ltS27_boxOk 4 ⟨19991, 20055, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_334 :
    ltS27_boxOk 4 ⟨20055, 20119, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_335 :
    ltS27_boxOk 4 ⟨20119, 20183, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_336 :
    ltS27_boxOk 4 ⟨20183, 20247, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_337 :
    ltS27_boxOk 4 ⟨20247, 20311, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_338 :
    ltS27_boxOk 4 ⟨20311, 20375, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_339 :
    ltS27_boxOk 4 ⟨20375, 20439, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_340 :
    ltS27_boxOk 4 ⟨20439, 20503, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_341 :
    ltS27_boxOk 4 ⟨20503, 20567, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_342 :
    ltS27_boxOk 4 ⟨20567, 20631, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_343 :
    ltS27_boxOk 4 ⟨20631, 20695, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_344 :
    ltS27_boxOk 4 ⟨20695, 20759, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_345 :
    ltS27_boxOk 4 ⟨20759, 20823, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_346 :
    ltS27_boxOk 4 ⟨20823, 20887, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_347 :
    ltS27_boxOk 4 ⟨20887, 20951, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_348 :
    ltS27_boxOk 4 ⟨20951, 21015, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_349 :
    ltS27_boxOk 4 ⟨21015, 21079, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_350 :
    ltS27_boxOk 4 ⟨21079, 21143, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_351 :
    ltS27_boxOk 4 ⟨21143, 21207, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_352 :
    ltS27_boxOk 4 ⟨21207, 21271, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_353 :
    ltS27_boxOk 4 ⟨21271, 21335, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_354 :
    ltS27_boxOk 4 ⟨21335, 21399, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_355 :
    ltS27_boxOk 4 ⟨21399, 21463, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_356 :
    ltS27_boxOk 4 ⟨21463, 21527, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_357 :
    ltS27_boxOk 4 ⟨21527, 21591, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_358 :
    ltS27_boxOk 4 ⟨21591, 21655, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_359 :
    ltS27_boxOk 4 ⟨21655, 21719, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_360 :
    ltS27_boxOk 4 ⟨21719, 21783, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_361 :
    ltS27_boxOk 4 ⟨21783, 21847, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_362 :
    ltS27_boxOk 4 ⟨21847, 21911, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_363 :
    ltS27_boxOk 4 ⟨21911, 21975, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_364 :
    ltS27_boxOk 4 ⟨21975, 22039, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_365 :
    ltS27_boxOk 4 ⟨22039, 22103, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_366 :
    ltS27_boxOk 4 ⟨22103, 22167, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_367 :
    ltS27_boxOk 4 ⟨22167, 22231, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_368 :
    ltS27_boxOk 4 ⟨22231, 22295, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_369 :
    ltS27_boxOk 4 ⟨22295, 22359, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_370 :
    ltS27_boxOk 4 ⟨22359, 22423, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_371 :
    ltS27_boxOk 4 ⟨22423, 22487, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_372 :
    ltS27_boxOk 4 ⟨22487, 22551, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_373 :
    ltS27_boxOk 4 ⟨22551, 22615, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_374 :
    ltS27_boxOk 4 ⟨22615, 22679, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_375 :
    ltS27_boxOk 4 ⟨22679, 22743, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_376 :
    ltS27_boxOk 4 ⟨22743, 22807, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_377 :
    ltS27_boxOk 4 ⟨22807, 22871, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_378 :
    ltS27_boxOk 4 ⟨22871, 22935, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_379 :
    ltS27_boxOk 4 ⟨22935, 22999, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_380 :
    ltS27_boxOk 4 ⟨22999, 23063, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_381 :
    ltS27_boxOk 4 ⟨23063, 23127, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_382 :
    ltS27_boxOk 4 ⟨23127, 23191, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_383 :
    ltS27_boxOk 4 ⟨23191, 23255, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_384 :
    ltS27_boxOk 4 ⟨23255, 23319, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_385 :
    ltS27_boxOk 4 ⟨23319, 23383, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_386 :
    ltS27_boxOk 4 ⟨23383, 23447, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_387 :
    ltS27_boxOk 4 ⟨23447, 23511, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_388 :
    ltS27_boxOk 4 ⟨23511, 23575, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_389 :
    ltS27_boxOk 4 ⟨23575, 23639, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_390 :
    ltS27_boxOk 4 ⟨23639, 23767, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_391 :
    ltS27_boxOk 4 ⟨23767, 23895, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_392 :
    ltS27_boxOk 4 ⟨23895, 24023, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_393 :
    ltS27_boxOk 4 ⟨24023, 24151, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_394 :
    ltS27_boxOk 4 ⟨24151, 24279, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_395 :
    ltS27_boxOk 4 ⟨24279, 24407, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_396 :
    ltS27_boxOk 4 ⟨24407, 24535, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_397 :
    ltS27_boxOk 4 ⟨24535, 24663, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_398 :
    ltS27_boxOk 4 ⟨24663, 24791, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_399 :
    ltS27_boxOk 4 ⟨24791, 24919, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_400 :
    ltS27_boxOk 4 ⟨24919, 25047, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_401 :
    ltS27_boxOk 4 ⟨25047, 25175, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_402 :
    ltS27_boxOk 4 ⟨25175, 25303, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_403 :
    ltS27_boxOk 4 ⟨25303, 25431, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_404 :
    ltS27_boxOk 4 ⟨25431, 25559, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_405 :
    ltS27_boxOk 4 ⟨25559, 25687, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_406 :
    ltS27_boxOk 4 ⟨25687, 25815, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_407 :
    ltS27_boxOk 4 ⟨25815, 25943, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_408 :
    ltS27_boxOk 4 ⟨25943, 26071, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_409 :
    ltS27_boxOk 4 ⟨26071, 26199, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_410 :
    ltS27_boxOk 4 ⟨26199, 26327, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_411 :
    ltS27_boxOk 4 ⟨26327, 26455, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_412 :
    ltS27_boxOk 4 ⟨26455, 26583, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_413 :
    ltS27_boxOk 4 ⟨26583, 26711, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_414 :
    ltS27_boxOk 4 ⟨26711, 26839, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_415 :
    ltS27_boxOk 4 ⟨26839, 26967, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_416 :
    ltS27_boxOk 4 ⟨26967, 27095, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_417 :
    ltS27_boxOk 4 ⟨27095, 27223, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_418 :
    ltS27_boxOk 4 ⟨27223, 27351, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_419 :
    ltS27_boxOk 4 ⟨27351, 27479, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_420 :
    ltS27_boxOk 4 ⟨27479, 27735, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_421 :
    ltS27_boxOk 4 ⟨27735, 27991, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_422 :
    ltS27_boxOk 4 ⟨27991, 28247, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_423 :
    ltS27_boxOk 4 ⟨28247, 28503, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_424 :
    ltS27_boxOk 4 ⟨28503, 28759, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_425 :
    ltS27_boxOk 4 ⟨28759, 29015, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_426 :
    ltS27_boxOk 4 ⟨29015, 29271, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_427 :
    ltS27_boxOk 4 ⟨29271, 29527, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_428 :
    ltS27_boxOk 4 ⟨29527, 29783, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_429 :
    ltS27_boxOk 4 ⟨29783, 30039, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_430 :
    ltS27_boxOk 4 ⟨30039, 30295, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_431 :
    ltS27_boxOk 4 ⟨30295, 30551, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_432 :
    ltS27_boxOk 4 ⟨30551, 30807, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_433 :
    ltS27_boxOk 4 ⟨30807, 31063, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_434 :
    ltS27_boxOk 4 ⟨31063, 31319, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_435 :
    ltS27_boxOk 4 ⟨31319, 31575, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_436 :
    ltS27_boxOk 4 ⟨31575, 31831, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_437 :
    ltS27_boxOk 4 ⟨31831, 32087, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_438 :
    ltS27_boxOk 4 ⟨32087, 32343, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_439 :
    ltS27_boxOk 4 ⟨32343, 32599, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_440 :
    ltS27_boxOk 4 ⟨32599, 32855, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_441 :
    ltS27_boxOk 4 ⟨32855, 33111, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_442 :
    ltS27_boxOk 4 ⟨33111, 33367, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_443 :
    ltS27_boxOk 4 ⟨33367, 33623, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_444 :
    ltS27_boxOk 4 ⟨33623, 33879, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_445 :
    ltS27_boxOk 4 ⟨33879, 34391, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_446 :
    ltS27_boxOk 4 ⟨34391, 34903, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_447 :
    ltS27_boxOk 4 ⟨34903, 35415, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_448 :
    ltS27_boxOk 4 ⟨35415, 35927, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_449 :
    ltS27_boxOk 4 ⟨35927, 36439, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_450 :
    ltS27_boxOk 4 ⟨36439, 36951, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_451 :
    ltS27_boxOk 4 ⟨36951, 37463, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_452 :
    ltS27_boxOk 4 ⟨37463, 37975, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_453 :
    ltS27_boxOk 4 ⟨37975, 38487, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_454 :
    ltS27_boxOk 4 ⟨38487, 38999, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_455 :
    ltS27_boxOk 4 ⟨38999, 39511, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_456 :
    ltS27_boxOk 4 ⟨39511, 40023, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_457 :
    ltS27_boxOk 4 ⟨40023, 40535, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_458 :
    ltS27_boxOk 4 ⟨40535, 41047, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_459 :
    ltS27_boxOk 4 ⟨41047, 41559, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_460 :
    ltS27_boxOk 4 ⟨41559, 42071, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_461 :
    ltS27_boxOk 4 ⟨42071, 42583, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_462 :
    ltS27_boxOk 4 ⟨42583, 43095, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_463 :
    ltS27_boxOk 4 ⟨43095, 43607, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_464 :
    ltS27_boxOk 4 ⟨43607, 44119, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_465 :
    ltS27_boxOk 4 ⟨44119, 44631, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_466 :
    ltS27_boxOk 4 ⟨44631, 45143, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_467 :
    ltS27_boxOk 4 ⟨45143, 46167, 2048, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_468 :
    ltS27_boxOk 4 ⟨46167, 47191, 2048, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_469 :
    ltS27_boxOk 4 ⟨47191, 48215, 2048, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_470 :
    ltS27_boxOk 4 ⟨48215, 49239, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_471 :
    ltS27_boxOk 4 ⟨49239, 50263, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_472 :
    ltS27_boxOk 4 ⟨50263, 51287, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_473 :
    ltS27_boxOk 4 ⟨51287, 52311, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_474 :
    ltS27_boxOk 4 ⟨52311, 53335, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_475 :
    ltS27_boxOk 4 ⟨53335, 54359, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_476 :
    ltS27_boxOk 4 ⟨54359, 55383, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_477 :
    ltS27_boxOk 4 ⟨55383, 56407, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_478 :
    ltS27_boxOk 4 ⟨56407, 57431, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_479 :
    ltS27_boxOk 4 ⟨57431, 58455, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_480 :
    ltS27_boxOk 4 ⟨58455, 59479, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_481 :
    ltS27_boxOk 4 ⟨59479, 60503, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_482 :
    ltS27_boxOk 4 ⟨60503, 61527, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_483 :
    ltS27_boxOk 4 ⟨61527, 62551, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_484 :
    ltS27_boxOk 4 ⟨62551, 63575, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_485 :
    ltS27_boxOk 4 ⟨63575, 64599, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_486 :
    ltS27_boxOk 4 ⟨64599, 65623, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_487 :
    ltS27_boxOk 4 ⟨65623, 66647, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_488 :
    ltS27_boxOk 4 ⟨66647, 67671, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_489 :
    ltS27_boxOk 4 ⟨67671, 69719, 2048, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_490 :
    ltS27_boxOk 4 ⟨69719, 71767, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_491 :
    ltS27_boxOk 4 ⟨71767, 73815, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_492 :
    ltS27_boxOk 4 ⟨73815, 75863, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_493 :
    ltS27_boxOk 4 ⟨75863, 77911, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_494 :
    ltS27_boxOk 4 ⟨77911, 79959, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_495 :
    ltS27_boxOk 4 ⟨79959, 82007, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_496 :
    ltS27_boxOk 4 ⟨82007, 84055, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_497 :
    ltS27_boxOk 4 ⟨84055, 86103, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_498 :
    ltS27_boxOk 4 ⟨86103, 88151, 2048, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_499 :
    ltS27_boxOk 4 ⟨88151, 90199, 2048, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_500 :
    ltS27_boxOk 4 ⟨90199, 92247, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_501 :
    ltS27_boxOk 4 ⟨92247, 94295, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_502 :
    ltS27_boxOk 4 ⟨94295, 96343, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_503 :
    ltS27_boxOk 4 ⟨96343, 98391, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_504 :
    ltS27_boxOk 4 ⟨98391, 100439, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_505 :
    ltS27_boxOk 4 ⟨100439, 102487, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_506 :
    ltS27_boxOk 4 ⟨102487, 104535, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_507 :
    ltS27_boxOk 4 ⟨104535, 106583, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_508 :
    ltS27_boxOk 4 ⟨106583, 108631, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_509 :
    ltS27_boxOk 4 ⟨108631, 110679, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_510 :
    ltS27_boxOk 4 ⟨110679, 114775, 2048, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_511 :
    ltS27_boxOk 4 ⟨229550, 237655, 4096, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_512 :
    ltS27_boxOk 4 ⟨237655, 245760, 4096, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      11023 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      5 1 (ltS27_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_59 <|
  hr
private theorem ltS27_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      13871 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      11023 2048 (ltS27_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_119 <|
  hr
private theorem ltS27_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      15063 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      13871 2048 (ltS27_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_179 <|
  hr
private theorem ltS27_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      15719 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      15063 2048 (ltS27_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_239 <|
  hr
private theorem ltS27_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      17879 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      15719 2048 (ltS27_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_299 <|
  hr
private theorem ltS27_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      21719 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      17879 2048 (ltS27_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_359 <|
  hr
private theorem ltS27_sp4_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      27479 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      21719 2048 (ltS27_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_419 <|
  hr
private theorem ltS27_sp4_ok_s7 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      58455 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      27479 2048 (ltS27_sp4_boxes_c7 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_472 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_473 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_474 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_475 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_476 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_477 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_478 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_479 <|
  hr
private theorem ltS27_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      58455 2048 ltS27_sp4_boxes_c8 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_480 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_481 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_482 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_483 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_484 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_485 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_486 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_487 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_488 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_489 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_490 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_491 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_492 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_493 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_494 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_495 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_496 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_497 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_498 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_499 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_500 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_501 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_502 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_503 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_504 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_505 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_506 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_507 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_508 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_509 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_510 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_511 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp4_512 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS27_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      4 60 1
      5 1 ltS27_sp4_boxes = true :=
  ltS27_sp4_ok_s0 <|
  ltS27_sp4_ok_s1 <|
  ltS27_sp4_ok_s2 <|
  ltS27_sp4_ok_s3 <|
  ltS27_sp4_ok_s4 <|
  ltS27_sp4_ok_s5 <|
  ltS27_sp4_ok_s6 <|
  ltS27_sp4_ok_s7 <|
  ltS27_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
