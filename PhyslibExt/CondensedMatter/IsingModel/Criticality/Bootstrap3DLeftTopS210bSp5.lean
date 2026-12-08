/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210bCore

/-!
# Single Spin Chunk 5 for `[0.505980, 0.506000] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS210b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210b_sp12_0 :
    ltS210b_boxOk 12 ⟨26624, 26625, 2048, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_1 :
    ltS210b_boxOk 12 ⟨26625, 26627, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_2 :
    ltS210b_boxOk 12 ⟨26627, 26631, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_3 :
    ltS210b_boxOk 12 ⟨26631, 26639, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_4 :
    ltS210b_boxOk 12 ⟨26639, 26647, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_5 :
    ltS210b_boxOk 12 ⟨26647, 26663, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_6 :
    ltS210b_boxOk 12 ⟨26663, 26679, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_7 :
    ltS210b_boxOk 12 ⟨26679, 26695, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_8 :
    ltS210b_boxOk 12 ⟨26695, 26711, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_9 :
    ltS210b_boxOk 12 ⟨26711, 26727, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_10 :
    ltS210b_boxOk 12 ⟨26727, 26743, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_11 :
    ltS210b_boxOk 12 ⟨26743, 26759, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_12 :
    ltS210b_boxOk 12 ⟨26759, 26775, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_13 :
    ltS210b_boxOk 12 ⟨26775, 26791, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_14 :
    ltS210b_boxOk 12 ⟨26791, 26823, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_15 :
    ltS210b_boxOk 12 ⟨26823, 26855, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_16 :
    ltS210b_boxOk 12 ⟨26855, 26887, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_17 :
    ltS210b_boxOk 12 ⟨26887, 26919, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_18 :
    ltS210b_boxOk 12 ⟨26919, 26951, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_19 :
    ltS210b_boxOk 12 ⟨26951, 26983, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_20 :
    ltS210b_boxOk 12 ⟨26983, 27015, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_21 :
    ltS210b_boxOk 12 ⟨27015, 27047, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_22 :
    ltS210b_boxOk 12 ⟨27047, 27079, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_23 :
    ltS210b_boxOk 12 ⟨27079, 27111, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_24 :
    ltS210b_boxOk 12 ⟨27111, 27143, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_25 :
    ltS210b_boxOk 12 ⟨27143, 27175, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_26 :
    ltS210b_boxOk 12 ⟨27175, 27207, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_27 :
    ltS210b_boxOk 12 ⟨27207, 27239, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_28 :
    ltS210b_boxOk 12 ⟨27239, 27271, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_29 :
    ltS210b_boxOk 12 ⟨27271, 27303, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_30 :
    ltS210b_boxOk 12 ⟨27303, 27335, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_31 :
    ltS210b_boxOk 12 ⟨27335, 27367, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_32 :
    ltS210b_boxOk 12 ⟨27367, 27399, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_33 :
    ltS210b_boxOk 12 ⟨27399, 27431, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_34 :
    ltS210b_boxOk 12 ⟨27431, 27463, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_35 :
    ltS210b_boxOk 12 ⟨27463, 27495, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_36 :
    ltS210b_boxOk 12 ⟨27495, 27527, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_37 :
    ltS210b_boxOk 12 ⟨27527, 27559, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_38 :
    ltS210b_boxOk 12 ⟨27559, 27591, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_39 :
    ltS210b_boxOk 12 ⟨27591, 27623, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_40 :
    ltS210b_boxOk 12 ⟨27623, 27655, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_41 :
    ltS210b_boxOk 12 ⟨27655, 27687, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_42 :
    ltS210b_boxOk 12 ⟨27687, 27719, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_43 :
    ltS210b_boxOk 12 ⟨27719, 27751, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_44 :
    ltS210b_boxOk 12 ⟨27751, 27815, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_45 :
    ltS210b_boxOk 12 ⟨27815, 27879, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_46 :
    ltS210b_boxOk 12 ⟨27879, 27943, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_47 :
    ltS210b_boxOk 12 ⟨27943, 28007, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_48 :
    ltS210b_boxOk 12 ⟨28007, 28071, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_49 :
    ltS210b_boxOk 12 ⟨28071, 28135, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_50 :
    ltS210b_boxOk 12 ⟨28135, 28199, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_51 :
    ltS210b_boxOk 12 ⟨28199, 28263, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_52 :
    ltS210b_boxOk 12 ⟨28263, 28327, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_53 :
    ltS210b_boxOk 12 ⟨28327, 28391, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_54 :
    ltS210b_boxOk 12 ⟨28391, 28455, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_55 :
    ltS210b_boxOk 12 ⟨28455, 28519, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_56 :
    ltS210b_boxOk 12 ⟨28519, 28583, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_57 :
    ltS210b_boxOk 12 ⟨28583, 28647, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_58 :
    ltS210b_boxOk 12 ⟨28647, 28711, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_59 :
    ltS210b_boxOk 12 ⟨28711, 28775, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_60 :
    ltS210b_boxOk 12 ⟨28775, 28839, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_61 :
    ltS210b_boxOk 12 ⟨28839, 28903, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_62 :
    ltS210b_boxOk 12 ⟨28903, 28967, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_63 :
    ltS210b_boxOk 12 ⟨28967, 29031, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_64 :
    ltS210b_boxOk 12 ⟨29031, 29095, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_65 :
    ltS210b_boxOk 12 ⟨29095, 29159, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_66 :
    ltS210b_boxOk 12 ⟨29159, 29223, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_67 :
    ltS210b_boxOk 12 ⟨29223, 29287, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_68 :
    ltS210b_boxOk 12 ⟨29287, 29351, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_69 :
    ltS210b_boxOk 12 ⟨29351, 29415, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_70 :
    ltS210b_boxOk 12 ⟨29415, 29479, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_71 :
    ltS210b_boxOk 12 ⟨29479, 29543, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_72 :
    ltS210b_boxOk 12 ⟨29543, 29607, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_73 :
    ltS210b_boxOk 12 ⟨29607, 29671, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_74 :
    ltS210b_boxOk 12 ⟨29671, 29735, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_75 :
    ltS210b_boxOk 12 ⟨29735, 29799, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_76 :
    ltS210b_boxOk 12 ⟨29799, 29863, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_77 :
    ltS210b_boxOk 12 ⟨29863, 29927, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_78 :
    ltS210b_boxOk 12 ⟨29927, 29991, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_79 :
    ltS210b_boxOk 12 ⟨29991, 30055, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_80 :
    ltS210b_boxOk 12 ⟨30055, 30119, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_81 :
    ltS210b_boxOk 12 ⟨30119, 30183, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_82 :
    ltS210b_boxOk 12 ⟨30183, 30247, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_83 :
    ltS210b_boxOk 12 ⟨30247, 30311, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_84 :
    ltS210b_boxOk 12 ⟨30311, 30375, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_85 :
    ltS210b_boxOk 12 ⟨30375, 30439, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_86 :
    ltS210b_boxOk 12 ⟨30439, 30503, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_87 :
    ltS210b_boxOk 12 ⟨30503, 30567, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_88 :
    ltS210b_boxOk 12 ⟨30567, 30631, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_89 :
    ltS210b_boxOk 12 ⟨30631, 30695, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_90 :
    ltS210b_boxOk 12 ⟨30695, 30759, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_91 :
    ltS210b_boxOk 12 ⟨30759, 30823, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_92 :
    ltS210b_boxOk 12 ⟨30823, 30887, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_93 :
    ltS210b_boxOk 12 ⟨30887, 30951, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_94 :
    ltS210b_boxOk 12 ⟨30951, 31015, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_95 :
    ltS210b_boxOk 12 ⟨31015, 31143, 2048, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_96 :
    ltS210b_boxOk 12 ⟨31143, 31271, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_97 :
    ltS210b_boxOk 12 ⟨31271, 31399, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_98 :
    ltS210b_boxOk 12 ⟨31399, 31527, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_99 :
    ltS210b_boxOk 12 ⟨31527, 31655, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_100 :
    ltS210b_boxOk 12 ⟨31655, 31783, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_101 :
    ltS210b_boxOk 12 ⟨31783, 31911, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_102 :
    ltS210b_boxOk 12 ⟨31911, 32039, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_103 :
    ltS210b_boxOk 12 ⟨32039, 32167, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_104 :
    ltS210b_boxOk 12 ⟨32167, 32295, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_105 :
    ltS210b_boxOk 12 ⟨32295, 32423, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_106 :
    ltS210b_boxOk 12 ⟨32423, 32551, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_107 :
    ltS210b_boxOk 12 ⟨32551, 32679, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_108 :
    ltS210b_boxOk 12 ⟨32679, 32807, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_109 :
    ltS210b_boxOk 12 ⟨32807, 32935, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_110 :
    ltS210b_boxOk 12 ⟨32935, 33063, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_111 :
    ltS210b_boxOk 12 ⟨33063, 33191, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_112 :
    ltS210b_boxOk 12 ⟨33191, 33319, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_113 :
    ltS210b_boxOk 12 ⟨33319, 33447, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_114 :
    ltS210b_boxOk 12 ⟨33447, 33575, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_115 :
    ltS210b_boxOk 12 ⟨33575, 33703, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_116 :
    ltS210b_boxOk 12 ⟨33703, 33831, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_117 :
    ltS210b_boxOk 12 ⟨33831, 33959, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_118 :
    ltS210b_boxOk 12 ⟨33959, 34087, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_119 :
    ltS210b_boxOk 12 ⟨34087, 34215, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_120 :
    ltS210b_boxOk 12 ⟨34215, 34343, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_121 :
    ltS210b_boxOk 12 ⟨34343, 34471, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_122 :
    ltS210b_boxOk 12 ⟨34471, 34599, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_123 :
    ltS210b_boxOk 12 ⟨34599, 34727, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_124 :
    ltS210b_boxOk 12 ⟨34727, 34855, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_125 :
    ltS210b_boxOk 12 ⟨34855, 34983, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_126 :
    ltS210b_boxOk 12 ⟨34983, 35111, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_127 :
    ltS210b_boxOk 12 ⟨35111, 35239, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_128 :
    ltS210b_boxOk 12 ⟨35239, 35367, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_129 :
    ltS210b_boxOk 12 ⟨35367, 35623, 2048, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_130 :
    ltS210b_boxOk 12 ⟨35623, 35879, 2048, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_131 :
    ltS210b_boxOk 12 ⟨35879, 36135, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_132 :
    ltS210b_boxOk 12 ⟨36135, 36391, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_133 :
    ltS210b_boxOk 12 ⟨36391, 36647, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_134 :
    ltS210b_boxOk 12 ⟨36647, 36903, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_135 :
    ltS210b_boxOk 12 ⟨36903, 37159, 2048, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_136 :
    ltS210b_boxOk 12 ⟨37159, 37415, 2048, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_137 :
    ltS210b_boxOk 12 ⟨37415, 37671, 2048, 21, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_138 :
    ltS210b_boxOk 12 ⟨37671, 37927, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_139 :
    ltS210b_boxOk 12 ⟨37927, 38183, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_140 :
    ltS210b_boxOk 12 ⟨38183, 38439, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_141 :
    ltS210b_boxOk 12 ⟨38439, 38695, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_142 :
    ltS210b_boxOk 12 ⟨38695, 38951, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_143 :
    ltS210b_boxOk 12 ⟨38951, 39207, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_144 :
    ltS210b_boxOk 12 ⟨39207, 39463, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_145 :
    ltS210b_boxOk 12 ⟨39463, 39719, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_146 :
    ltS210b_boxOk 12 ⟨39719, 39975, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_147 :
    ltS210b_boxOk 12 ⟨39975, 40231, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_148 :
    ltS210b_boxOk 12 ⟨40231, 40487, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_149 :
    ltS210b_boxOk 12 ⟨40487, 40743, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_150 :
    ltS210b_boxOk 12 ⟨40743, 40999, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_151 :
    ltS210b_boxOk 12 ⟨40999, 41255, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_152 :
    ltS210b_boxOk 12 ⟨41255, 41511, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_153 :
    ltS210b_boxOk 12 ⟨41511, 41767, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_154 :
    ltS210b_boxOk 12 ⟨41767, 42023, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_155 :
    ltS210b_boxOk 12 ⟨42023, 42279, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_156 :
    ltS210b_boxOk 12 ⟨42279, 42535, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_157 :
    ltS210b_boxOk 12 ⟨42535, 43047, 2048, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_158 :
    ltS210b_boxOk 12 ⟨43047, 43559, 2048, 20, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_159 :
    ltS210b_boxOk 12 ⟨43559, 44071, 2048, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_160 :
    ltS210b_boxOk 12 ⟨44071, 44583, 2048, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_161 :
    ltS210b_boxOk 12 ⟨44583, 45095, 2048, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_162 :
    ltS210b_boxOk 12 ⟨45095, 45607, 2048, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_163 :
    ltS210b_boxOk 12 ⟨45607, 46119, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_164 :
    ltS210b_boxOk 12 ⟨46119, 46631, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_165 :
    ltS210b_boxOk 12 ⟨46631, 47143, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_166 :
    ltS210b_boxOk 12 ⟨47143, 47655, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_167 :
    ltS210b_boxOk 12 ⟨47655, 48167, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_168 :
    ltS210b_boxOk 12 ⟨48167, 48679, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_169 :
    ltS210b_boxOk 12 ⟨48679, 49191, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_170 :
    ltS210b_boxOk 12 ⟨49191, 49703, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_171 :
    ltS210b_boxOk 12 ⟨49703, 50215, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_172 :
    ltS210b_boxOk 12 ⟨50215, 50727, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_173 :
    ltS210b_boxOk 12 ⟨50727, 51239, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_174 :
    ltS210b_boxOk 12 ⟨51239, 51751, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_175 :
    ltS210b_boxOk 12 ⟨51751, 52263, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_176 :
    ltS210b_boxOk 12 ⟨52263, 52775, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_177 :
    ltS210b_boxOk 12 ⟨52775, 53287, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_178 :
    ltS210b_boxOk 12 ⟨53287, 53799, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_179 :
    ltS210b_boxOk 12 ⟨53799, 54311, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_180 :
    ltS210b_boxOk 12 ⟨54311, 55335, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_181 :
    ltS210b_boxOk 12 ⟨55335, 56359, 2048, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_182 :
    ltS210b_boxOk 12 ⟨56359, 57383, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_183 :
    ltS210b_boxOk 12 ⟨57383, 58407, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_184 :
    ltS210b_boxOk 12 ⟨58407, 59431, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_185 :
    ltS210b_boxOk 12 ⟨59431, 60455, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_186 :
    ltS210b_boxOk 12 ⟨60455, 61479, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_187 :
    ltS210b_boxOk 12 ⟨61479, 62503, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_188 :
    ltS210b_boxOk 12 ⟨62503, 63527, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_189 :
    ltS210b_boxOk 12 ⟨63527, 64551, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_190 :
    ltS210b_boxOk 12 ⟨64551, 65575, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_191 :
    ltS210b_boxOk 12 ⟨65575, 66599, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_192 :
    ltS210b_boxOk 12 ⟨66599, 67623, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_193 :
    ltS210b_boxOk 12 ⟨67623, 68647, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_194 :
    ltS210b_boxOk 12 ⟨68647, 69671, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_195 :
    ltS210b_boxOk 12 ⟨69671, 70695, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_196 :
    ltS210b_boxOk 12 ⟨70695, 71719, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_197 :
    ltS210b_boxOk 12 ⟨71719, 72743, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_198 :
    ltS210b_boxOk 12 ⟨72743, 73767, 2048, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_199 :
    ltS210b_boxOk 12 ⟨73767, 74791, 2048, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_200 :
    ltS210b_boxOk 12 ⟨74791, 75815, 2048, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_201 :
    ltS210b_boxOk 12 ⟨75815, 77863, 2048, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_202 :
    ltS210b_boxOk 12 ⟨77863, 79911, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_203 :
    ltS210b_boxOk 12 ⟨79911, 81959, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_204 :
    ltS210b_boxOk 12 ⟨81959, 84007, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_205 :
    ltS210b_boxOk 12 ⟨84007, 86055, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_206 :
    ltS210b_boxOk 12 ⟨86055, 88103, 2048, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_207 :
    ltS210b_boxOk 12 ⟨88103, 90151, 2048, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_208 :
    ltS210b_boxOk 12 ⟨90151, 92199, 2048, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_209 :
    ltS210b_boxOk 12 ⟨92199, 94247, 2048, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_210 :
    ltS210b_boxOk 12 ⟨94247, 96295, 2048, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_211 :
    ltS210b_boxOk 12 ⟨96295, 98343, 2048, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_212 :
    ltS210b_boxOk 12 ⟨98343, 100391, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_213 :
    ltS210b_boxOk 12 ⟨100391, 102439, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_214 :
    ltS210b_boxOk 12 ⟨102439, 104487, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_215 :
    ltS210b_boxOk 12 ⟨104487, 106535, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_216 :
    ltS210b_boxOk 12 ⟨106535, 108583, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_217 :
    ltS210b_boxOk 12 ⟨108583, 110631, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_218 :
    ltS210b_boxOk 12 ⟨110631, 112679, 2048, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_219 :
    ltS210b_boxOk 12 ⟨112679, 114727, 2048, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_220 :
    ltS210b_boxOk 12 ⟨114727, 116775, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_221 :
    ltS210b_boxOk 12 ⟨116775, 120871, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_222 :
    ltS210b_boxOk 12 ⟨120871, 122880, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      12 60 1
      28775 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      12 60 1
      13 1 (ltS210b_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_59 <|
  hr
private theorem ltS210b_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      12 60 1
      34215 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      12 60 1
      28775 2048 (ltS210b_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_119 <|
  hr
private theorem ltS210b_sp12_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      12 60 1
      54311 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      12 60 1
      34215 2048 (ltS210b_sp12_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_179 <|
  hr
private theorem ltS210b_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      12 60 1
      54311 2048 ltS210b_sp12_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp12_222 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210b_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      12 60 1
      13 1 ltS210b_sp12_boxes = true :=
  ltS210b_sp12_ok_s0 <|
  ltS210b_sp12_ok_s1 <|
  ltS210b_sp12_ok_s2 <|
  ltS210b_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
