/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS56Core

/-!
# Single Spin Chunk 0 for `[0.51485, 0.51500] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS56` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS56_sp2_0 :
    ltS56_boxOk 2 ⟨6144, 6145, 2048, 29, 12, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_1 :
    ltS56_boxOk 2 ⟨6145, 6147, 2048, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_2 :
    ltS56_boxOk 2 ⟨6147, 6151, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_3 :
    ltS56_boxOk 2 ⟨6151, 6159, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_4 :
    ltS56_boxOk 2 ⟨6159, 6175, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_5 :
    ltS56_boxOk 2 ⟨6175, 6207, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_6 :
    ltS56_boxOk 2 ⟨6207, 6271, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_7 :
    ltS56_boxOk 2 ⟨6271, 6335, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_8 :
    ltS56_boxOk 2 ⟨6335, 6399, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_9 :
    ltS56_boxOk 2 ⟨6399, 6463, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_10 :
    ltS56_boxOk 2 ⟨6463, 6527, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_11 :
    ltS56_boxOk 2 ⟨6527, 6655, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_12 :
    ltS56_boxOk 2 ⟨6655, 6783, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_13 :
    ltS56_boxOk 2 ⟨6783, 6911, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_14 :
    ltS56_boxOk 2 ⟨6911, 7039, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_15 :
    ltS56_boxOk 2 ⟨7039, 7167, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_16 :
    ltS56_boxOk 2 ⟨7167, 7295, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_17 :
    ltS56_boxOk 2 ⟨7295, 7423, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_18 :
    ltS56_boxOk 2 ⟨7423, 7551, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_19 :
    ltS56_boxOk 2 ⟨7551, 7679, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_20 :
    ltS56_boxOk 2 ⟨7679, 7807, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_21 :
    ltS56_boxOk 2 ⟨7807, 7935, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_22 :
    ltS56_boxOk 2 ⟨7935, 8063, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_23 :
    ltS56_boxOk 2 ⟨8063, 8191, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_24 :
    ltS56_boxOk 2 ⟨8191, 8319, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_25 :
    ltS56_boxOk 2 ⟨8319, 8447, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_26 :
    ltS56_boxOk 2 ⟨8447, 8575, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_27 :
    ltS56_boxOk 2 ⟨8575, 8703, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_28 :
    ltS56_boxOk 2 ⟨8703, 8831, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_29 :
    ltS56_boxOk 2 ⟨8831, 8959, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_30 :
    ltS56_boxOk 2 ⟨8959, 9087, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_31 :
    ltS56_boxOk 2 ⟨9087, 9215, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_32 :
    ltS56_boxOk 2 ⟨9215, 9343, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_33 :
    ltS56_boxOk 2 ⟨9343, 9471, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_34 :
    ltS56_boxOk 2 ⟨9471, 9599, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_35 :
    ltS56_boxOk 2 ⟨9599, 9727, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_36 :
    ltS56_boxOk 2 ⟨9727, 9855, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_37 :
    ltS56_boxOk 2 ⟨9855, 9983, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_38 :
    ltS56_boxOk 2 ⟨9983, 10111, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_39 :
    ltS56_boxOk 2 ⟨10111, 10175, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_40 :
    ltS56_boxOk 2 ⟨10175, 10239, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_41 :
    ltS56_boxOk 2 ⟨10239, 10303, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_42 :
    ltS56_boxOk 2 ⟨10303, 10367, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_43 :
    ltS56_boxOk 2 ⟨10367, 10431, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_44 :
    ltS56_boxOk 2 ⟨10431, 10495, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_45 :
    ltS56_boxOk 2 ⟨10495, 10559, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_46 :
    ltS56_boxOk 2 ⟨10559, 10623, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_47 :
    ltS56_boxOk 2 ⟨10623, 10687, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_48 :
    ltS56_boxOk 2 ⟨10687, 10751, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_49 :
    ltS56_boxOk 2 ⟨10751, 10815, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_50 :
    ltS56_boxOk 2 ⟨10815, 10879, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_51 :
    ltS56_boxOk 2 ⟨10879, 10943, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_52 :
    ltS56_boxOk 2 ⟨10943, 11007, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_53 :
    ltS56_boxOk 2 ⟨11007, 11071, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_54 :
    ltS56_boxOk 2 ⟨11071, 11135, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_55 :
    ltS56_boxOk 2 ⟨11135, 11199, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_56 :
    ltS56_boxOk 2 ⟨11199, 11231, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_57 :
    ltS56_boxOk 2 ⟨11231, 11263, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_58 :
    ltS56_boxOk 2 ⟨11263, 11295, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_59 :
    ltS56_boxOk 2 ⟨11295, 11327, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_60 :
    ltS56_boxOk 2 ⟨11327, 11359, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_61 :
    ltS56_boxOk 2 ⟨11359, 11391, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_62 :
    ltS56_boxOk 2 ⟨11391, 11423, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_63 :
    ltS56_boxOk 2 ⟨11423, 11455, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_64 :
    ltS56_boxOk 2 ⟨11455, 11487, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_65 :
    ltS56_boxOk 2 ⟨11487, 11519, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_66 :
    ltS56_boxOk 2 ⟨11519, 11551, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_67 :
    ltS56_boxOk 2 ⟨11551, 11583, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_68 :
    ltS56_boxOk 2 ⟨11583, 11615, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_69 :
    ltS56_boxOk 2 ⟨11615, 11631, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_70 :
    ltS56_boxOk 2 ⟨11631, 11647, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_71 :
    ltS56_boxOk 2 ⟨11647, 11663, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_72 :
    ltS56_boxOk 2 ⟨11663, 11679, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_73 :
    ltS56_boxOk 2 ⟨11679, 11695, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_74 :
    ltS56_boxOk 2 ⟨11695, 11711, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_75 :
    ltS56_boxOk 2 ⟨11711, 11727, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_76 :
    ltS56_boxOk 2 ⟨11727, 11743, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_77 :
    ltS56_boxOk 2 ⟨11743, 11759, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_78 :
    ltS56_boxOk 2 ⟨11759, 11767, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_79 :
    ltS56_boxOk 2 ⟨11767, 11775, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_80 :
    ltS56_boxOk 2 ⟨11775, 11783, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_81 :
    ltS56_boxOk 2 ⟨11783, 11791, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_82 :
    ltS56_boxOk 2 ⟨11791, 11799, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_83 :
    ltS56_boxOk 2 ⟨11799, 11807, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_84 :
    ltS56_boxOk 2 ⟨11807, 11815, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_85 :
    ltS56_boxOk 2 ⟨11815, 11823, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_86 :
    ltS56_boxOk 2 ⟨11823, 11831, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_87 :
    ltS56_boxOk 2 ⟨11831, 11839, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_88 :
    ltS56_boxOk 2 ⟨11839, 11847, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_89 :
    ltS56_boxOk 2 ⟨11847, 11855, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_90 :
    ltS56_boxOk 2 ⟨11855, 11863, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_91 :
    ltS56_boxOk 2 ⟨11863, 11871, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_92 :
    ltS56_boxOk 2 ⟨11871, 11879, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_93 :
    ltS56_boxOk 2 ⟨11879, 11887, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_94 :
    ltS56_boxOk 2 ⟨11887, 11903, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_95 :
    ltS56_boxOk 2 ⟨11903, 11919, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_96 :
    ltS56_boxOk 2 ⟨11919, 11935, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_97 :
    ltS56_boxOk 2 ⟨11935, 11951, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_98 :
    ltS56_boxOk 2 ⟨11951, 11967, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_99 :
    ltS56_boxOk 2 ⟨11967, 11983, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_100 :
    ltS56_boxOk 2 ⟨11983, 11999, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_101 :
    ltS56_boxOk 2 ⟨11999, 12015, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_102 :
    ltS56_boxOk 2 ⟨12015, 12031, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_103 :
    ltS56_boxOk 2 ⟨12031, 12063, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_104 :
    ltS56_boxOk 2 ⟨12063, 12095, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_105 :
    ltS56_boxOk 2 ⟨12095, 12127, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_106 :
    ltS56_boxOk 2 ⟨12127, 12159, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_107 :
    ltS56_boxOk 2 ⟨12159, 12191, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_108 :
    ltS56_boxOk 2 ⟨12191, 12223, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_109 :
    ltS56_boxOk 2 ⟨12223, 12255, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_110 :
    ltS56_boxOk 2 ⟨12255, 12287, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_111 :
    ltS56_boxOk 2 ⟨12287, 12319, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_112 :
    ltS56_boxOk 2 ⟨12319, 12351, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_113 :
    ltS56_boxOk 2 ⟨12351, 12383, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_114 :
    ltS56_boxOk 2 ⟨12383, 12447, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_115 :
    ltS56_boxOk 2 ⟨12447, 12511, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_116 :
    ltS56_boxOk 2 ⟨12511, 12575, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_117 :
    ltS56_boxOk 2 ⟨12575, 12639, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_118 :
    ltS56_boxOk 2 ⟨12639, 12703, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_119 :
    ltS56_boxOk 2 ⟨12703, 12767, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_120 :
    ltS56_boxOk 2 ⟨12767, 12831, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_121 :
    ltS56_boxOk 2 ⟨12831, 12895, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_122 :
    ltS56_boxOk 2 ⟨12895, 12959, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_123 :
    ltS56_boxOk 2 ⟨12959, 13023, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_124 :
    ltS56_boxOk 2 ⟨13023, 13087, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_125 :
    ltS56_boxOk 2 ⟨13087, 13151, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_126 :
    ltS56_boxOk 2 ⟨13151, 13215, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_127 :
    ltS56_boxOk 2 ⟨13215, 13279, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_128 :
    ltS56_boxOk 2 ⟨13279, 13343, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_129 :
    ltS56_boxOk 2 ⟨13343, 13407, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_130 :
    ltS56_boxOk 2 ⟨13407, 13471, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_131 :
    ltS56_boxOk 2 ⟨13471, 13599, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_132 :
    ltS56_boxOk 2 ⟨13599, 13727, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_133 :
    ltS56_boxOk 2 ⟨13727, 13855, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_134 :
    ltS56_boxOk 2 ⟨13855, 13983, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_135 :
    ltS56_boxOk 2 ⟨13983, 14111, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_136 :
    ltS56_boxOk 2 ⟨14111, 14239, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_137 :
    ltS56_boxOk 2 ⟨14239, 14367, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_138 :
    ltS56_boxOk 2 ⟨14367, 14495, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_139 :
    ltS56_boxOk 2 ⟨14495, 14623, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_140 :
    ltS56_boxOk 2 ⟨14623, 14751, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_141 :
    ltS56_boxOk 2 ⟨14751, 14879, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_142 :
    ltS56_boxOk 2 ⟨14879, 15007, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_143 :
    ltS56_boxOk 2 ⟨15007, 15135, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_144 :
    ltS56_boxOk 2 ⟨15135, 15263, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_145 :
    ltS56_boxOk 2 ⟨15263, 15391, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_146 :
    ltS56_boxOk 2 ⟨15391, 15519, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_147 :
    ltS56_boxOk 2 ⟨15519, 15647, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_148 :
    ltS56_boxOk 2 ⟨15647, 15775, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_149 :
    ltS56_boxOk 2 ⟨15775, 15903, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_150 :
    ltS56_boxOk 2 ⟨15903, 16031, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_151 :
    ltS56_boxOk 2 ⟨16031, 16159, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_152 :
    ltS56_boxOk 2 ⟨16159, 16287, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_153 :
    ltS56_boxOk 2 ⟨16287, 16415, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_154 :
    ltS56_boxOk 2 ⟨16415, 16671, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_155 :
    ltS56_boxOk 2 ⟨16671, 16927, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_156 :
    ltS56_boxOk 2 ⟨16927, 17183, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_157 :
    ltS56_boxOk 2 ⟨17183, 17439, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_158 :
    ltS56_boxOk 2 ⟨17439, 17695, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_159 :
    ltS56_boxOk 2 ⟨17695, 17951, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_160 :
    ltS56_boxOk 2 ⟨17951, 18207, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_161 :
    ltS56_boxOk 2 ⟨18207, 18463, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_162 :
    ltS56_boxOk 2 ⟨18463, 18719, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_163 :
    ltS56_boxOk 2 ⟨18719, 18975, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_164 :
    ltS56_boxOk 2 ⟨18975, 19231, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_165 :
    ltS56_boxOk 2 ⟨19231, 19487, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_166 :
    ltS56_boxOk 2 ⟨19487, 19743, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_167 :
    ltS56_boxOk 2 ⟨19743, 19999, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_168 :
    ltS56_boxOk 2 ⟨19999, 20255, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_169 :
    ltS56_boxOk 2 ⟨20255, 20511, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_170 :
    ltS56_boxOk 2 ⟨20511, 20767, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_171 :
    ltS56_boxOk 2 ⟨20767, 21023, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_172 :
    ltS56_boxOk 2 ⟨21023, 21279, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_173 :
    ltS56_boxOk 2 ⟨21279, 21535, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_174 :
    ltS56_boxOk 2 ⟨21535, 21791, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_175 :
    ltS56_boxOk 2 ⟨21791, 22047, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_176 :
    ltS56_boxOk 2 ⟨22047, 22559, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_177 :
    ltS56_boxOk 2 ⟨22559, 23071, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_178 :
    ltS56_boxOk 2 ⟨23071, 23583, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_179 :
    ltS56_boxOk 2 ⟨23583, 24095, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_180 :
    ltS56_boxOk 2 ⟨24095, 24607, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_181 :
    ltS56_boxOk 2 ⟨24607, 25119, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_182 :
    ltS56_boxOk 2 ⟨25119, 25631, 2048, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_183 :
    ltS56_boxOk 2 ⟨25631, 26143, 2048, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_184 :
    ltS56_boxOk 2 ⟨26143, 26655, 2048, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_185 :
    ltS56_boxOk 2 ⟨26655, 27167, 2048, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_186 :
    ltS56_boxOk 2 ⟨27167, 27679, 2048, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_187 :
    ltS56_boxOk 2 ⟨27679, 28191, 2048, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_188 :
    ltS56_boxOk 2 ⟨28191, 28703, 2048, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_189 :
    ltS56_boxOk 2 ⟨28703, 29215, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_190 :
    ltS56_boxOk 2 ⟨29215, 29727, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_191 :
    ltS56_boxOk 2 ⟨29727, 30239, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_192 :
    ltS56_boxOk 2 ⟨30239, 31263, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_193 :
    ltS56_boxOk 2 ⟨31263, 32287, 2048, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_194 :
    ltS56_boxOk 2 ⟨32287, 33311, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_195 :
    ltS56_boxOk 2 ⟨33311, 34335, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_196 :
    ltS56_boxOk 2 ⟨34335, 35359, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_197 :
    ltS56_boxOk 2 ⟨35359, 36383, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_198 :
    ltS56_boxOk 2 ⟨36383, 37407, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_199 :
    ltS56_boxOk 2 ⟨37407, 38431, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_200 :
    ltS56_boxOk 2 ⟨38431, 39455, 2048, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_201 :
    ltS56_boxOk 2 ⟨39455, 40479, 2048, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_202 :
    ltS56_boxOk 2 ⟨40479, 41503, 2048, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_203 :
    ltS56_boxOk 2 ⟨41503, 42527, 2048, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_204 :
    ltS56_boxOk 2 ⟨42527, 43551, 2048, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_205 :
    ltS56_boxOk 2 ⟨43551, 45599, 2048, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_206 :
    ltS56_boxOk 2 ⟨45599, 47647, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_207 :
    ltS56_boxOk 2 ⟨47647, 49695, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_208 :
    ltS56_boxOk 2 ⟨49695, 51743, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_209 :
    ltS56_boxOk 2 ⟨51743, 53791, 2048, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_210 :
    ltS56_boxOk 2 ⟨53791, 55839, 2048, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_211 :
    ltS56_boxOk 2 ⟨55839, 57887, 2048, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_212 :
    ltS56_boxOk 2 ⟨57887, 59935, 2048, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_213 :
    ltS56_boxOk 2 ⟨59935, 61983, 2048, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_214 :
    ltS56_boxOk 2 ⟨61983, 64031, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_215 :
    ltS56_boxOk 2 ⟨64031, 66079, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_216 :
    ltS56_boxOk 2 ⟨66079, 68127, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_217 :
    ltS56_boxOk 2 ⟨68127, 72223, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_218 :
    ltS56_boxOk 2 ⟨72223, 76319, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_219 :
    ltS56_boxOk 2 ⟨76319, 80415, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_220 :
    ltS56_boxOk 2 ⟨80415, 84511, 2048, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_221 :
    ltS56_boxOk 2 ⟨84511, 88607, 2048, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_222 :
    ltS56_boxOk 2 ⟨88607, 92703, 2048, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_223 :
    ltS56_boxOk 2 ⟨92703, 96799, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_224 :
    ltS56_boxOk 2 ⟨96799, 100895, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_225 :
    ltS56_boxOk 2 ⟨100895, 104991, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_226 :
    ltS56_boxOk 2 ⟨104991, 109087, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_227 :
    ltS56_boxOk 2 ⟨109087, 113183, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_228 :
    ltS56_boxOk 2 ⟨113183, 121375, 2048, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_229 :
    ltS56_boxOk 2 ⟨121375, 122880, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp2_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      2 60 1
      11327 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      2 60 1
      3 1 (ltS56_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_59 <|
  hr
private theorem ltS56_sp2_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      2 60 1
      12767 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      2 60 1
      11327 2048 (ltS56_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_119 <|
  hr
private theorem ltS56_sp2_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      2 60 1
      24095 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      2 60 1
      12767 2048 (ltS56_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_179 <|
  hr
private theorem ltS56_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      2 60 1
      24095 2048 ltS56_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp2_229 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS56_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      2 60 1
      3 1 ltS56_sp2_boxes = true :=
  ltS56_sp2_ok_s0 <|
  ltS56_sp2_ok_s1 <|
  ltS56_sp2_ok_s2 <|
  ltS56_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
