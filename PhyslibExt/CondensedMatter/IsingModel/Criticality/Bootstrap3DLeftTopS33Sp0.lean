/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Core

/-!
# Single Spin Chunk 0 for `[0.5089, 0.5090] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS33` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS33_sp2_0 :
    ltS33_boxOk 2 ⟨12288, 12289, 4096, 35, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_1 :
    ltS33_boxOk 2 ⟨12289, 12291, 4096, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_2 :
    ltS33_boxOk 2 ⟨12291, 12295, 4096, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_3 :
    ltS33_boxOk 2 ⟨12295, 12303, 4096, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_4 :
    ltS33_boxOk 2 ⟨12303, 12319, 4096, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_5 :
    ltS33_boxOk 2 ⟨12319, 12351, 4096, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_6 :
    ltS33_boxOk 2 ⟨12351, 12415, 4096, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_7 :
    ltS33_boxOk 2 ⟨12415, 12543, 4096, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_8 :
    ltS33_boxOk 2 ⟨12543, 12671, 4096, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_9 :
    ltS33_boxOk 2 ⟨12671, 12799, 4096, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_10 :
    ltS33_boxOk 2 ⟨12799, 13055, 4096, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_11 :
    ltS33_boxOk 2 ⟨13055, 13311, 4096, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_12 :
    ltS33_boxOk 2 ⟨13311, 13567, 4096, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_13 :
    ltS33_boxOk 2 ⟨13567, 13823, 4096, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_14 :
    ltS33_boxOk 2 ⟨13823, 14079, 4096, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_15 :
    ltS33_boxOk 2 ⟨14079, 14335, 4096, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_16 :
    ltS33_boxOk 2 ⟨14335, 14591, 4096, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_17 :
    ltS33_boxOk 2 ⟨14591, 14847, 4096, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_18 :
    ltS33_boxOk 2 ⟨14847, 15103, 4096, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_19 :
    ltS33_boxOk 2 ⟨15103, 15359, 4096, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_20 :
    ltS33_boxOk 2 ⟨15359, 15615, 4096, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_21 :
    ltS33_boxOk 2 ⟨15615, 15871, 4096, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_22 :
    ltS33_boxOk 2 ⟨15871, 16127, 4096, 35, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_23 :
    ltS33_boxOk 2 ⟨16127, 16383, 4096, 35, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_24 :
    ltS33_boxOk 2 ⟨16383, 16639, 4096, 35, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_25 :
    ltS33_boxOk 2 ⟨16639, 16895, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_26 :
    ltS33_boxOk 2 ⟨16895, 17151, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_27 :
    ltS33_boxOk 2 ⟨17151, 17407, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_28 :
    ltS33_boxOk 2 ⟨17407, 17663, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_29 :
    ltS33_boxOk 2 ⟨17663, 17919, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_30 :
    ltS33_boxOk 2 ⟨17919, 18175, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_31 :
    ltS33_boxOk 2 ⟨18175, 18431, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_32 :
    ltS33_boxOk 2 ⟨18431, 18687, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_33 :
    ltS33_boxOk 2 ⟨18687, 18943, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_34 :
    ltS33_boxOk 2 ⟨18943, 19199, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_35 :
    ltS33_boxOk 2 ⟨19199, 19455, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_36 :
    ltS33_boxOk 2 ⟨19455, 19711, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_37 :
    ltS33_boxOk 2 ⟨19711, 19967, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_38 :
    ltS33_boxOk 2 ⟨19967, 20223, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_39 :
    ltS33_boxOk 2 ⟨20223, 20479, 4096, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_40 :
    ltS33_boxOk 2 ⟨20479, 20735, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_41 :
    ltS33_boxOk 2 ⟨20735, 20991, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_42 :
    ltS33_boxOk 2 ⟨20991, 21247, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_43 :
    ltS33_boxOk 2 ⟨21247, 21503, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_44 :
    ltS33_boxOk 2 ⟨21503, 21759, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_45 :
    ltS33_boxOk 2 ⟨21759, 22015, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_46 :
    ltS33_boxOk 2 ⟨22015, 22271, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_47 :
    ltS33_boxOk 2 ⟨22271, 22527, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_48 :
    ltS33_boxOk 2 ⟨22527, 22655, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_49 :
    ltS33_boxOk 2 ⟨22655, 22783, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_50 :
    ltS33_boxOk 2 ⟨22783, 22911, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_51 :
    ltS33_boxOk 2 ⟨22911, 23039, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_52 :
    ltS33_boxOk 2 ⟨23039, 23167, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_53 :
    ltS33_boxOk 2 ⟨23167, 23295, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_54 :
    ltS33_boxOk 2 ⟨23295, 23423, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_55 :
    ltS33_boxOk 2 ⟨23423, 23487, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_56 :
    ltS33_boxOk 2 ⟨23487, 23551, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_57 :
    ltS33_boxOk 2 ⟨23551, 23615, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_58 :
    ltS33_boxOk 2 ⟨23615, 23679, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_59 :
    ltS33_boxOk 2 ⟨23679, 23743, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_60 :
    ltS33_boxOk 2 ⟨23743, 23775, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_61 :
    ltS33_boxOk 2 ⟨23775, 23807, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_62 :
    ltS33_boxOk 2 ⟨23807, 23839, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_63 :
    ltS33_boxOk 2 ⟨23839, 23855, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_64 :
    ltS33_boxOk 2 ⟨23855, 23871, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_65 :
    ltS33_boxOk 2 ⟨23871, 23887, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_66 :
    ltS33_boxOk 2 ⟨23887, 23895, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_67 :
    ltS33_boxOk 2 ⟨23895, 23903, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_68 :
    ltS33_boxOk 2 ⟨23903, 23911, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_69 :
    ltS33_boxOk 2 ⟨23911, 23919, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_70 :
    ltS33_boxOk 2 ⟨23919, 23927, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_71 :
    ltS33_boxOk 2 ⟨23927, 23943, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_72 :
    ltS33_boxOk 2 ⟨23943, 23959, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_73 :
    ltS33_boxOk 2 ⟨23959, 23975, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_74 :
    ltS33_boxOk 2 ⟨23975, 24007, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_75 :
    ltS33_boxOk 2 ⟨24007, 24039, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_76 :
    ltS33_boxOk 2 ⟨24039, 24071, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_77 :
    ltS33_boxOk 2 ⟨24071, 24135, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_78 :
    ltS33_boxOk 2 ⟨24135, 24199, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_79 :
    ltS33_boxOk 2 ⟨24199, 24263, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_80 :
    ltS33_boxOk 2 ⟨24263, 24327, 4096, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_81 :
    ltS33_boxOk 2 ⟨24327, 24455, 4096, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_82 :
    ltS33_boxOk 2 ⟨24455, 24583, 4096, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_83 :
    ltS33_boxOk 2 ⟨24583, 24711, 4096, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_84 :
    ltS33_boxOk 2 ⟨24711, 24839, 4096, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_85 :
    ltS33_boxOk 2 ⟨24839, 24967, 4096, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_86 :
    ltS33_boxOk 2 ⟨24967, 25095, 4096, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_87 :
    ltS33_boxOk 2 ⟨25095, 25351, 4096, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_88 :
    ltS33_boxOk 2 ⟨25351, 25607, 4096, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_89 :
    ltS33_boxOk 2 ⟨25607, 25863, 4096, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_90 :
    ltS33_boxOk 2 ⟨25863, 26119, 4096, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_91 :
    ltS33_boxOk 2 ⟨26119, 26375, 4096, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_92 :
    ltS33_boxOk 2 ⟨26375, 26631, 4096, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_93 :
    ltS33_boxOk 2 ⟨26631, 26887, 4096, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_94 :
    ltS33_boxOk 2 ⟨26887, 27143, 4096, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_95 :
    ltS33_boxOk 2 ⟨27143, 27655, 4096, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_96 :
    ltS33_boxOk 2 ⟨27655, 28167, 4096, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_97 :
    ltS33_boxOk 2 ⟨28167, 28679, 4096, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_98 :
    ltS33_boxOk 2 ⟨28679, 29191, 4096, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_99 :
    ltS33_boxOk 2 ⟨29191, 29703, 4096, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_100 :
    ltS33_boxOk 2 ⟨29703, 30215, 4096, 33, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_101 :
    ltS33_boxOk 2 ⟨30215, 30727, 4096, 33, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_102 :
    ltS33_boxOk 2 ⟨30727, 31239, 4096, 33, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_103 :
    ltS33_boxOk 2 ⟨31239, 31751, 4096, 33, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_104 :
    ltS33_boxOk 2 ⟨31751, 32775, 4096, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_105 :
    ltS33_boxOk 2 ⟨32775, 33799, 4096, 32, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_106 :
    ltS33_boxOk 2 ⟨33799, 34823, 4096, 32, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_107 :
    ltS33_boxOk 2 ⟨34823, 35847, 4096, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_108 :
    ltS33_boxOk 2 ⟨35847, 36871, 4096, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_109 :
    ltS33_boxOk 2 ⟨36871, 37895, 4096, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_110 :
    ltS33_boxOk 2 ⟨37895, 38919, 4096, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_111 :
    ltS33_boxOk 2 ⟨38919, 39943, 4096, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_112 :
    ltS33_boxOk 2 ⟨39943, 40967, 4096, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_113 :
    ltS33_boxOk 2 ⟨40967, 41991, 4096, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_114 :
    ltS33_boxOk 2 ⟨41991, 44039, 4096, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_115 :
    ltS33_boxOk 2 ⟨44039, 46087, 4096, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_116 :
    ltS33_boxOk 2 ⟨46087, 48135, 4096, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_117 :
    ltS33_boxOk 2 ⟨48135, 50183, 4096, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_118 :
    ltS33_boxOk 2 ⟨50183, 52231, 4096, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_119 :
    ltS33_boxOk 2 ⟨52231, 54279, 4096, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_120 :
    ltS33_boxOk 2 ⟨54279, 56327, 4096, 30, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_121 :
    ltS33_boxOk 2 ⟨56327, 58375, 4096, 30, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_122 :
    ltS33_boxOk 2 ⟨58375, 60423, 4096, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_123 :
    ltS33_boxOk 2 ⟨60423, 62471, 4096, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_124 :
    ltS33_boxOk 2 ⟨62471, 64519, 4096, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_125 :
    ltS33_boxOk 2 ⟨64519, 66567, 4096, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_126 :
    ltS33_boxOk 2 ⟨66567, 68615, 4096, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_127 :
    ltS33_boxOk 2 ⟨68615, 72711, 4096, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_128 :
    ltS33_boxOk 2 ⟨72711, 76807, 4096, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_129 :
    ltS33_boxOk 2 ⟨76807, 80903, 4096, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_130 :
    ltS33_boxOk 2 ⟨80903, 84999, 4096, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_131 :
    ltS33_boxOk 2 ⟨84999, 89095, 4096, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_132 :
    ltS33_boxOk 2 ⟨89095, 93191, 4096, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_133 :
    ltS33_boxOk 2 ⟨93191, 97287, 4096, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_134 :
    ltS33_boxOk 2 ⟨97287, 101383, 4096, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_135 :
    ltS33_boxOk 2 ⟨101383, 105479, 4096, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_136 :
    ltS33_boxOk 2 ⟨105479, 109575, 4096, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_137 :
    ltS33_boxOk 2 ⟨109575, 113671, 4096, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_138 :
    ltS33_boxOk 2 ⟨113671, 117767, 4096, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_139 :
    ltS33_boxOk 2 ⟨117767, 121863, 4096, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_140 :
    ltS33_boxOk 2 ⟨121863, 130055, 4096, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_141 :
    ltS33_boxOk 2 ⟨130055, 138247, 4096, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_142 :
    ltS33_boxOk 2 ⟨138247, 146439, 4096, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_143 :
    ltS33_boxOk 2 ⟨146439, 154631, 4096, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_144 :
    ltS33_boxOk 2 ⟨154631, 162823, 4096, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_145 :
    ltS33_boxOk 2 ⟨162823, 171015, 4096, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_146 :
    ltS33_boxOk 2 ⟨171015, 179207, 4096, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_147 :
    ltS33_boxOk 2 ⟨179207, 187399, 4096, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_148 :
    ltS33_boxOk 2 ⟨187399, 195591, 4096, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_149 :
    ltS33_boxOk 2 ⟨195591, 203783, 4096, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_150 :
    ltS33_boxOk 2 ⟨203783, 211975, 4096, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_151 :
    ltS33_boxOk 2 ⟨211975, 220167, 4096, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_152 :
    ltS33_boxOk 2 ⟨220167, 228359, 4096, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_153 :
    ltS33_boxOk 2 ⟨228359, 244743, 4096, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_154 :
    ltS33_boxOk 2 ⟨244743, 261127, 4096, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_155 :
    ltS33_boxOk 2 ⟨261127, 277511, 4096, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_156 :
    ltS33_boxOk 2 ⟨277511, 294912, 4096, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      2 72 1
      23743 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      2 72 1
      3 1 (ltS33_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_59 <|
  hr
private theorem ltS33_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      2 72 1
      54279 4096 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      2 72 1
      23743 4096 (ltS33_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_119 <|
  hr
private theorem ltS33_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      2 72 1
      54279 4096 ltS33_sp2_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp2_156 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS33_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      2 72 1
      3 1 ltS33_sp2_boxes = true :=
  ltS33_sp2_ok_s0 <|
  ltS33_sp2_ok_s1 <|
  ltS33_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
