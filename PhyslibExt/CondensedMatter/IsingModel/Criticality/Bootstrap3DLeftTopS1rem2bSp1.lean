/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bCore

/-!
# Single Spin Chunk 1 for `[0.5028125, 0.5030] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS1rem2b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2b_sp4_0 :
    ltS1rem2b_boxOk 4 ⟨5120, 5121, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_1 :
    ltS1rem2b_boxOk 4 ⟨5121, 5123, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_2 :
    ltS1rem2b_boxOk 4 ⟨5123, 5127, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_3 :
    ltS1rem2b_boxOk 4 ⟨5127, 5135, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_4 :
    ltS1rem2b_boxOk 4 ⟨5135, 5151, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_5 :
    ltS1rem2b_boxOk 4 ⟨5151, 5183, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_6 :
    ltS1rem2b_boxOk 4 ⟨5183, 5247, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_7 :
    ltS1rem2b_boxOk 4 ⟨5247, 5311, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_8 :
    ltS1rem2b_boxOk 4 ⟨5311, 5375, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_9 :
    ltS1rem2b_boxOk 4 ⟨5375, 5439, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_10 :
    ltS1rem2b_boxOk 4 ⟨5439, 5503, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_11 :
    ltS1rem2b_boxOk 4 ⟨5503, 5567, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_12 :
    ltS1rem2b_boxOk 4 ⟨5567, 5631, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_13 :
    ltS1rem2b_boxOk 4 ⟨5631, 5695, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_14 :
    ltS1rem2b_boxOk 4 ⟨5695, 5759, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_15 :
    ltS1rem2b_boxOk 4 ⟨5759, 5823, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_16 :
    ltS1rem2b_boxOk 4 ⟨5823, 5887, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_17 :
    ltS1rem2b_boxOk 4 ⟨5887, 5951, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_18 :
    ltS1rem2b_boxOk 4 ⟨5951, 6015, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_19 :
    ltS1rem2b_boxOk 4 ⟨6015, 6079, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_20 :
    ltS1rem2b_boxOk 4 ⟨6079, 6143, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_21 :
    ltS1rem2b_boxOk 4 ⟨6143, 6207, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_22 :
    ltS1rem2b_boxOk 4 ⟨6207, 6271, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_23 :
    ltS1rem2b_boxOk 4 ⟨6271, 6335, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_24 :
    ltS1rem2b_boxOk 4 ⟨6335, 6399, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_25 :
    ltS1rem2b_boxOk 4 ⟨6399, 6463, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_26 :
    ltS1rem2b_boxOk 4 ⟨6463, 6527, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_27 :
    ltS1rem2b_boxOk 4 ⟨6527, 6591, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_28 :
    ltS1rem2b_boxOk 4 ⟨6591, 6655, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_29 :
    ltS1rem2b_boxOk 4 ⟨6655, 6719, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_30 :
    ltS1rem2b_boxOk 4 ⟨6719, 6783, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_31 :
    ltS1rem2b_boxOk 4 ⟨6783, 6815, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_32 :
    ltS1rem2b_boxOk 4 ⟨6815, 6847, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_33 :
    ltS1rem2b_boxOk 4 ⟨6847, 6879, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_34 :
    ltS1rem2b_boxOk 4 ⟨6879, 6911, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_35 :
    ltS1rem2b_boxOk 4 ⟨6911, 6943, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_36 :
    ltS1rem2b_boxOk 4 ⟨6943, 6975, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_37 :
    ltS1rem2b_boxOk 4 ⟨6975, 7007, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_38 :
    ltS1rem2b_boxOk 4 ⟨7007, 7039, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_39 :
    ltS1rem2b_boxOk 4 ⟨7039, 7071, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_40 :
    ltS1rem2b_boxOk 4 ⟨7071, 7103, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_41 :
    ltS1rem2b_boxOk 4 ⟨7103, 7135, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_42 :
    ltS1rem2b_boxOk 4 ⟨7135, 7151, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_43 :
    ltS1rem2b_boxOk 4 ⟨7151, 7167, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_44 :
    ltS1rem2b_boxOk 4 ⟨7167, 7183, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_45 :
    ltS1rem2b_boxOk 4 ⟨7183, 7199, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_46 :
    ltS1rem2b_boxOk 4 ⟨7199, 7215, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_47 :
    ltS1rem2b_boxOk 4 ⟨7215, 7231, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_48 :
    ltS1rem2b_boxOk 4 ⟨7231, 7247, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_49 :
    ltS1rem2b_boxOk 4 ⟨7247, 7263, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_50 :
    ltS1rem2b_boxOk 4 ⟨7263, 7279, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_51 :
    ltS1rem2b_boxOk 4 ⟨7279, 7295, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_52 :
    ltS1rem2b_boxOk 4 ⟨7295, 7311, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_53 :
    ltS1rem2b_boxOk 4 ⟨7311, 7327, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_54 :
    ltS1rem2b_boxOk 4 ⟨7327, 7343, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_55 :
    ltS1rem2b_boxOk 4 ⟨7343, 7359, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_56 :
    ltS1rem2b_boxOk 4 ⟨7359, 7375, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_57 :
    ltS1rem2b_boxOk 4 ⟨7375, 7391, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_58 :
    ltS1rem2b_boxOk 4 ⟨7391, 7407, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_59 :
    ltS1rem2b_boxOk 4 ⟨7407, 7423, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_60 :
    ltS1rem2b_boxOk 4 ⟨7423, 7439, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_61 :
    ltS1rem2b_boxOk 4 ⟨7439, 7471, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_62 :
    ltS1rem2b_boxOk 4 ⟨7471, 7503, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_63 :
    ltS1rem2b_boxOk 4 ⟨7503, 7535, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_64 :
    ltS1rem2b_boxOk 4 ⟨7535, 7567, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_65 :
    ltS1rem2b_boxOk 4 ⟨7567, 7599, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_66 :
    ltS1rem2b_boxOk 4 ⟨7599, 7631, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_67 :
    ltS1rem2b_boxOk 4 ⟨7631, 7663, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_68 :
    ltS1rem2b_boxOk 4 ⟨7663, 7695, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_69 :
    ltS1rem2b_boxOk 4 ⟨7695, 7727, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_70 :
    ltS1rem2b_boxOk 4 ⟨7727, 7791, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_71 :
    ltS1rem2b_boxOk 4 ⟨7791, 7855, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_72 :
    ltS1rem2b_boxOk 4 ⟨7855, 7919, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_73 :
    ltS1rem2b_boxOk 4 ⟨7919, 7983, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_74 :
    ltS1rem2b_boxOk 4 ⟨7983, 8047, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_75 :
    ltS1rem2b_boxOk 4 ⟨8047, 8111, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_76 :
    ltS1rem2b_boxOk 4 ⟨8111, 8175, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_77 :
    ltS1rem2b_boxOk 4 ⟨8175, 8239, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_78 :
    ltS1rem2b_boxOk 4 ⟨8239, 8303, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_79 :
    ltS1rem2b_boxOk 4 ⟨8303, 8367, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_80 :
    ltS1rem2b_boxOk 4 ⟨8367, 8431, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_81 :
    ltS1rem2b_boxOk 4 ⟨8431, 8495, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_82 :
    ltS1rem2b_boxOk 4 ⟨8495, 8623, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_83 :
    ltS1rem2b_boxOk 4 ⟨8623, 8751, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_84 :
    ltS1rem2b_boxOk 4 ⟨8751, 8879, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_85 :
    ltS1rem2b_boxOk 4 ⟨8879, 9007, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_86 :
    ltS1rem2b_boxOk 4 ⟨9007, 9135, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_87 :
    ltS1rem2b_boxOk 4 ⟨9135, 9263, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_88 :
    ltS1rem2b_boxOk 4 ⟨9263, 9391, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_89 :
    ltS1rem2b_boxOk 4 ⟨9391, 9519, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_90 :
    ltS1rem2b_boxOk 4 ⟨9519, 9647, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_91 :
    ltS1rem2b_boxOk 4 ⟨9647, 9775, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_92 :
    ltS1rem2b_boxOk 4 ⟨9775, 9903, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_93 :
    ltS1rem2b_boxOk 4 ⟨9903, 10031, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_94 :
    ltS1rem2b_boxOk 4 ⟨10031, 10159, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_95 :
    ltS1rem2b_boxOk 4 ⟨10159, 10287, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_96 :
    ltS1rem2b_boxOk 4 ⟨10287, 10415, 1024, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_97 :
    ltS1rem2b_boxOk 4 ⟨10415, 10671, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_98 :
    ltS1rem2b_boxOk 4 ⟨10671, 10927, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_99 :
    ltS1rem2b_boxOk 4 ⟨10927, 11183, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_100 :
    ltS1rem2b_boxOk 4 ⟨11183, 11439, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_101 :
    ltS1rem2b_boxOk 4 ⟨11439, 11695, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_102 :
    ltS1rem2b_boxOk 4 ⟨11695, 11951, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_103 :
    ltS1rem2b_boxOk 4 ⟨11951, 12207, 1024, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_104 :
    ltS1rem2b_boxOk 4 ⟨12207, 12463, 1024, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_105 :
    ltS1rem2b_boxOk 4 ⟨12463, 12719, 1024, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_106 :
    ltS1rem2b_boxOk 4 ⟨12719, 12975, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_107 :
    ltS1rem2b_boxOk 4 ⟨12975, 13231, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_108 :
    ltS1rem2b_boxOk 4 ⟨13231, 13487, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_109 :
    ltS1rem2b_boxOk 4 ⟨13487, 13743, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_110 :
    ltS1rem2b_boxOk 4 ⟨13743, 13999, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_111 :
    ltS1rem2b_boxOk 4 ⟨13999, 14255, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_112 :
    ltS1rem2b_boxOk 4 ⟨14255, 14767, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_113 :
    ltS1rem2b_boxOk 4 ⟨14767, 15279, 1024, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_114 :
    ltS1rem2b_boxOk 4 ⟨15279, 15791, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_115 :
    ltS1rem2b_boxOk 4 ⟨15791, 16303, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_116 :
    ltS1rem2b_boxOk 4 ⟨16303, 16815, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_117 :
    ltS1rem2b_boxOk 4 ⟨16815, 17327, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_118 :
    ltS1rem2b_boxOk 4 ⟨17327, 17839, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_119 :
    ltS1rem2b_boxOk 4 ⟨17839, 18351, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_120 :
    ltS1rem2b_boxOk 4 ⟨18351, 18863, 1024, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_121 :
    ltS1rem2b_boxOk 4 ⟨18863, 19375, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_122 :
    ltS1rem2b_boxOk 4 ⟨19375, 19887, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_123 :
    ltS1rem2b_boxOk 4 ⟨19887, 20399, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_124 :
    ltS1rem2b_boxOk 4 ⟨20399, 21423, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_125 :
    ltS1rem2b_boxOk 4 ⟨21423, 22447, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_126 :
    ltS1rem2b_boxOk 4 ⟨22447, 23471, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_127 :
    ltS1rem2b_boxOk 4 ⟨23471, 24495, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_128 :
    ltS1rem2b_boxOk 4 ⟨24495, 25519, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_129 :
    ltS1rem2b_boxOk 4 ⟨25519, 26543, 1024, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_130 :
    ltS1rem2b_boxOk 4 ⟨26543, 27567, 1024, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_131 :
    ltS1rem2b_boxOk 4 ⟨27567, 28591, 1024, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_132 :
    ltS1rem2b_boxOk 4 ⟨28591, 29615, 1024, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_133 :
    ltS1rem2b_boxOk 4 ⟨29615, 30639, 1024, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_134 :
    ltS1rem2b_boxOk 4 ⟨30639, 32687, 1024, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_135 :
    ltS1rem2b_boxOk 4 ⟨32687, 34735, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_136 :
    ltS1rem2b_boxOk 4 ⟨34735, 36783, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_137 :
    ltS1rem2b_boxOk 4 ⟨36783, 38831, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_138 :
    ltS1rem2b_boxOk 4 ⟨38831, 40879, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_139 :
    ltS1rem2b_boxOk 4 ⟨40879, 42927, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_140 :
    ltS1rem2b_boxOk 4 ⟨42927, 44975, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_141 :
    ltS1rem2b_boxOk 4 ⟨44975, 47023, 1024, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_142 :
    ltS1rem2b_boxOk 4 ⟨47023, 49071, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_143 :
    ltS1rem2b_boxOk 4 ⟨49071, 51119, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_144 :
    ltS1rem2b_boxOk 4 ⟨51119, 55215, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_145 :
    ltS1rem2b_boxOk 4 ⟨110430, 116655, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_146 :
    ltS1rem2b_boxOk 4 ⟨116655, 122880, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      4 60 1
      7423 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      4 60 1
      5 1 (ltS1rem2b_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_59 <|
  hr
private theorem ltS1rem2b_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      4 60 1
      18351 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      4 60 1
      7423 1024 (ltS1rem2b_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_119 <|
  hr
private theorem ltS1rem2b_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      4 60 1
      18351 1024 ltS1rem2b_sp4_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp4_146 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem2b_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      4 60 1
      5 1 ltS1rem2b_sp4_boxes = true :=
  ltS1rem2b_sp4_ok_s0 <|
  ltS1rem2b_sp4_ok_s1 <|
  ltS1rem2b_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
