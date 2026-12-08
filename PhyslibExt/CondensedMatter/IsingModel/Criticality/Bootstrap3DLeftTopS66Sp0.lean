/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS66Core

/-!
# Single Spin Chunk 0 for `[0.51680, 0.51700] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS66` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS66_sp2_0 :
    ltS66_boxOk 2 ⟨6144, 6145, 2048, 29, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_1 :
    ltS66_boxOk 2 ⟨6145, 6147, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_2 :
    ltS66_boxOk 2 ⟨6147, 6151, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_3 :
    ltS66_boxOk 2 ⟨6151, 6159, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_4 :
    ltS66_boxOk 2 ⟨6159, 6175, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_5 :
    ltS66_boxOk 2 ⟨6175, 6207, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_6 :
    ltS66_boxOk 2 ⟨6207, 6271, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_7 :
    ltS66_boxOk 2 ⟨6271, 6399, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_8 :
    ltS66_boxOk 2 ⟨6399, 6527, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_9 :
    ltS66_boxOk 2 ⟨6527, 6655, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_10 :
    ltS66_boxOk 2 ⟨6655, 6783, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_11 :
    ltS66_boxOk 2 ⟨6783, 6911, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_12 :
    ltS66_boxOk 2 ⟨6911, 7039, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_13 :
    ltS66_boxOk 2 ⟨7039, 7167, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_14 :
    ltS66_boxOk 2 ⟨7167, 7295, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_15 :
    ltS66_boxOk 2 ⟨7295, 7423, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_16 :
    ltS66_boxOk 2 ⟨7423, 7551, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_17 :
    ltS66_boxOk 2 ⟨7551, 7679, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_18 :
    ltS66_boxOk 2 ⟨7679, 7807, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_19 :
    ltS66_boxOk 2 ⟨7807, 7935, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_20 :
    ltS66_boxOk 2 ⟨7935, 8063, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_21 :
    ltS66_boxOk 2 ⟨8063, 8191, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_22 :
    ltS66_boxOk 2 ⟨8191, 8319, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_23 :
    ltS66_boxOk 2 ⟨8319, 8447, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_24 :
    ltS66_boxOk 2 ⟨8447, 8575, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_25 :
    ltS66_boxOk 2 ⟨8575, 8703, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_26 :
    ltS66_boxOk 2 ⟨8703, 8831, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_27 :
    ltS66_boxOk 2 ⟨8831, 8959, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_28 :
    ltS66_boxOk 2 ⟨8959, 9087, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_29 :
    ltS66_boxOk 2 ⟨9087, 9215, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_30 :
    ltS66_boxOk 2 ⟨9215, 9343, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_31 :
    ltS66_boxOk 2 ⟨9343, 9471, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_32 :
    ltS66_boxOk 2 ⟨9471, 9599, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_33 :
    ltS66_boxOk 2 ⟨9599, 9727, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_34 :
    ltS66_boxOk 2 ⟨9727, 9791, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_35 :
    ltS66_boxOk 2 ⟨9791, 9855, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_36 :
    ltS66_boxOk 2 ⟨9855, 9919, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_37 :
    ltS66_boxOk 2 ⟨9919, 9983, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_38 :
    ltS66_boxOk 2 ⟨9983, 10047, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_39 :
    ltS66_boxOk 2 ⟨10047, 10111, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_40 :
    ltS66_boxOk 2 ⟨10111, 10175, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_41 :
    ltS66_boxOk 2 ⟨10175, 10239, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_42 :
    ltS66_boxOk 2 ⟨10239, 10303, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_43 :
    ltS66_boxOk 2 ⟨10303, 10367, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_44 :
    ltS66_boxOk 2 ⟨10367, 10431, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_45 :
    ltS66_boxOk 2 ⟨10431, 10495, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_46 :
    ltS66_boxOk 2 ⟨10495, 10559, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_47 :
    ltS66_boxOk 2 ⟨10559, 10623, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_48 :
    ltS66_boxOk 2 ⟨10623, 10655, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_49 :
    ltS66_boxOk 2 ⟨10655, 10687, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_50 :
    ltS66_boxOk 2 ⟨10687, 10719, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_51 :
    ltS66_boxOk 2 ⟨10719, 10751, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_52 :
    ltS66_boxOk 2 ⟨10751, 10783, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_53 :
    ltS66_boxOk 2 ⟨10783, 10815, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_54 :
    ltS66_boxOk 2 ⟨10815, 10847, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_55 :
    ltS66_boxOk 2 ⟨10847, 10879, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_56 :
    ltS66_boxOk 2 ⟨10879, 10911, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_57 :
    ltS66_boxOk 2 ⟨10911, 10943, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_58 :
    ltS66_boxOk 2 ⟨10943, 10975, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_59 :
    ltS66_boxOk 2 ⟨10975, 11007, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_60 :
    ltS66_boxOk 2 ⟨11007, 11023, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_61 :
    ltS66_boxOk 2 ⟨11023, 11039, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_62 :
    ltS66_boxOk 2 ⟨11039, 11055, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_63 :
    ltS66_boxOk 2 ⟨11055, 11071, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_64 :
    ltS66_boxOk 2 ⟨11071, 11087, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_65 :
    ltS66_boxOk 2 ⟨11087, 11103, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_66 :
    ltS66_boxOk 2 ⟨11103, 11119, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_67 :
    ltS66_boxOk 2 ⟨11119, 11135, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_68 :
    ltS66_boxOk 2 ⟨11135, 11151, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_69 :
    ltS66_boxOk 2 ⟨11151, 11167, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_70 :
    ltS66_boxOk 2 ⟨11167, 11183, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_71 :
    ltS66_boxOk 2 ⟨11183, 11199, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_72 :
    ltS66_boxOk 2 ⟨11199, 11215, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_73 :
    ltS66_boxOk 2 ⟨11215, 11231, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_74 :
    ltS66_boxOk 2 ⟨11231, 11247, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_75 :
    ltS66_boxOk 2 ⟨11247, 11263, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_76 :
    ltS66_boxOk 2 ⟨11263, 11279, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_77 :
    ltS66_boxOk 2 ⟨11279, 11295, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_78 :
    ltS66_boxOk 2 ⟨11295, 11311, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_79 :
    ltS66_boxOk 2 ⟨11311, 11327, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_80 :
    ltS66_boxOk 2 ⟨11327, 11343, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_81 :
    ltS66_boxOk 2 ⟨11343, 11359, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_82 :
    ltS66_boxOk 2 ⟨11359, 11391, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_83 :
    ltS66_boxOk 2 ⟨11391, 11423, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_84 :
    ltS66_boxOk 2 ⟨11423, 11455, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_85 :
    ltS66_boxOk 2 ⟨11455, 11487, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_86 :
    ltS66_boxOk 2 ⟨11487, 11519, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_87 :
    ltS66_boxOk 2 ⟨11519, 11551, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_88 :
    ltS66_boxOk 2 ⟨11551, 11583, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_89 :
    ltS66_boxOk 2 ⟨11583, 11615, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_90 :
    ltS66_boxOk 2 ⟨11615, 11647, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_91 :
    ltS66_boxOk 2 ⟨11647, 11679, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_92 :
    ltS66_boxOk 2 ⟨11679, 11711, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_93 :
    ltS66_boxOk 2 ⟨11711, 11743, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_94 :
    ltS66_boxOk 2 ⟨11743, 11807, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_95 :
    ltS66_boxOk 2 ⟨11807, 11871, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_96 :
    ltS66_boxOk 2 ⟨11871, 11935, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_97 :
    ltS66_boxOk 2 ⟨11935, 11999, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_98 :
    ltS66_boxOk 2 ⟨11999, 12063, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_99 :
    ltS66_boxOk 2 ⟨12063, 12127, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_100 :
    ltS66_boxOk 2 ⟨12127, 12191, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_101 :
    ltS66_boxOk 2 ⟨12191, 12255, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_102 :
    ltS66_boxOk 2 ⟨12255, 12319, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_103 :
    ltS66_boxOk 2 ⟨12319, 12383, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_104 :
    ltS66_boxOk 2 ⟨12383, 12447, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_105 :
    ltS66_boxOk 2 ⟨12447, 12511, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_106 :
    ltS66_boxOk 2 ⟨12511, 12575, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_107 :
    ltS66_boxOk 2 ⟨12575, 12639, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_108 :
    ltS66_boxOk 2 ⟨12639, 12703, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_109 :
    ltS66_boxOk 2 ⟨12703, 12767, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_110 :
    ltS66_boxOk 2 ⟨12767, 12831, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_111 :
    ltS66_boxOk 2 ⟨12831, 12895, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_112 :
    ltS66_boxOk 2 ⟨12895, 12959, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_113 :
    ltS66_boxOk 2 ⟨12959, 13087, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_114 :
    ltS66_boxOk 2 ⟨13087, 13215, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_115 :
    ltS66_boxOk 2 ⟨13215, 13343, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_116 :
    ltS66_boxOk 2 ⟨13343, 13471, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_117 :
    ltS66_boxOk 2 ⟨13471, 13599, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_118 :
    ltS66_boxOk 2 ⟨13599, 13727, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_119 :
    ltS66_boxOk 2 ⟨13727, 13855, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_120 :
    ltS66_boxOk 2 ⟨13855, 13983, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_121 :
    ltS66_boxOk 2 ⟨13983, 14111, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_122 :
    ltS66_boxOk 2 ⟨14111, 14239, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_123 :
    ltS66_boxOk 2 ⟨14239, 14367, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_124 :
    ltS66_boxOk 2 ⟨14367, 14495, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_125 :
    ltS66_boxOk 2 ⟨14495, 14623, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_126 :
    ltS66_boxOk 2 ⟨14623, 14751, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_127 :
    ltS66_boxOk 2 ⟨14751, 14879, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_128 :
    ltS66_boxOk 2 ⟨14879, 15007, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_129 :
    ltS66_boxOk 2 ⟨15007, 15135, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_130 :
    ltS66_boxOk 2 ⟨15135, 15263, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_131 :
    ltS66_boxOk 2 ⟨15263, 15391, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_132 :
    ltS66_boxOk 2 ⟨15391, 15519, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_133 :
    ltS66_boxOk 2 ⟨15519, 15647, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_134 :
    ltS66_boxOk 2 ⟨15647, 15775, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_135 :
    ltS66_boxOk 2 ⟨15775, 15903, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_136 :
    ltS66_boxOk 2 ⟨15903, 16031, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_137 :
    ltS66_boxOk 2 ⟨16031, 16159, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_138 :
    ltS66_boxOk 2 ⟨16159, 16287, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_139 :
    ltS66_boxOk 2 ⟨16287, 16415, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_140 :
    ltS66_boxOk 2 ⟨16415, 16543, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_141 :
    ltS66_boxOk 2 ⟨16543, 16671, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_142 :
    ltS66_boxOk 2 ⟨16671, 16799, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_143 :
    ltS66_boxOk 2 ⟨16799, 16927, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_144 :
    ltS66_boxOk 2 ⟨16927, 17055, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_145 :
    ltS66_boxOk 2 ⟨17055, 17183, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_146 :
    ltS66_boxOk 2 ⟨17183, 17311, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_147 :
    ltS66_boxOk 2 ⟨17311, 17439, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_148 :
    ltS66_boxOk 2 ⟨17439, 17567, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_149 :
    ltS66_boxOk 2 ⟨17567, 17695, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_150 :
    ltS66_boxOk 2 ⟨17695, 17823, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_151 :
    ltS66_boxOk 2 ⟨17823, 17951, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_152 :
    ltS66_boxOk 2 ⟨17951, 18207, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_153 :
    ltS66_boxOk 2 ⟨18207, 18463, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_154 :
    ltS66_boxOk 2 ⟨18463, 18719, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_155 :
    ltS66_boxOk 2 ⟨18719, 18975, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_156 :
    ltS66_boxOk 2 ⟨18975, 19231, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_157 :
    ltS66_boxOk 2 ⟨19231, 19487, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_158 :
    ltS66_boxOk 2 ⟨19487, 19743, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_159 :
    ltS66_boxOk 2 ⟨19743, 19999, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_160 :
    ltS66_boxOk 2 ⟨19999, 20255, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_161 :
    ltS66_boxOk 2 ⟨20255, 20511, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_162 :
    ltS66_boxOk 2 ⟨20511, 20767, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_163 :
    ltS66_boxOk 2 ⟨20767, 21023, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_164 :
    ltS66_boxOk 2 ⟨21023, 21279, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_165 :
    ltS66_boxOk 2 ⟨21279, 21535, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_166 :
    ltS66_boxOk 2 ⟨21535, 21791, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_167 :
    ltS66_boxOk 2 ⟨21791, 22047, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_168 :
    ltS66_boxOk 2 ⟨22047, 22303, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_169 :
    ltS66_boxOk 2 ⟨22303, 22559, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_170 :
    ltS66_boxOk 2 ⟨22559, 22815, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_171 :
    ltS66_boxOk 2 ⟨22815, 23071, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_172 :
    ltS66_boxOk 2 ⟨23071, 23327, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_173 :
    ltS66_boxOk 2 ⟨23327, 23583, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_174 :
    ltS66_boxOk 2 ⟨23583, 23839, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_175 :
    ltS66_boxOk 2 ⟨23839, 24095, 2048, 25, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_176 :
    ltS66_boxOk 2 ⟨24095, 24351, 2048, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_177 :
    ltS66_boxOk 2 ⟨24351, 24607, 2048, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_178 :
    ltS66_boxOk 2 ⟨24607, 25119, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_179 :
    ltS66_boxOk 2 ⟨25119, 25631, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_180 :
    ltS66_boxOk 2 ⟨25631, 26143, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_181 :
    ltS66_boxOk 2 ⟨26143, 26655, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_182 :
    ltS66_boxOk 2 ⟨26655, 27167, 2048, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_183 :
    ltS66_boxOk 2 ⟨27167, 27679, 2048, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_184 :
    ltS66_boxOk 2 ⟨27679, 28191, 2048, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_185 :
    ltS66_boxOk 2 ⟨28191, 28703, 2048, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_186 :
    ltS66_boxOk 2 ⟨28703, 29215, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_187 :
    ltS66_boxOk 2 ⟨29215, 29727, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_188 :
    ltS66_boxOk 2 ⟨29727, 30239, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_189 :
    ltS66_boxOk 2 ⟨30239, 30751, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_190 :
    ltS66_boxOk 2 ⟨30751, 31263, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_191 :
    ltS66_boxOk 2 ⟨31263, 31775, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_192 :
    ltS66_boxOk 2 ⟨31775, 32287, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_193 :
    ltS66_boxOk 2 ⟨32287, 32799, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_194 :
    ltS66_boxOk 2 ⟨32799, 33311, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_195 :
    ltS66_boxOk 2 ⟨33311, 33823, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_196 :
    ltS66_boxOk 2 ⟨33823, 34847, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_197 :
    ltS66_boxOk 2 ⟨34847, 35871, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_198 :
    ltS66_boxOk 2 ⟨35871, 36895, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_199 :
    ltS66_boxOk 2 ⟨36895, 37919, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_200 :
    ltS66_boxOk 2 ⟨37919, 38943, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_201 :
    ltS66_boxOk 2 ⟨38943, 39967, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_202 :
    ltS66_boxOk 2 ⟨39967, 40991, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_203 :
    ltS66_boxOk 2 ⟨40991, 42015, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_204 :
    ltS66_boxOk 2 ⟨42015, 43039, 2048, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_205 :
    ltS66_boxOk 2 ⟨43039, 44063, 2048, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_206 :
    ltS66_boxOk 2 ⟨44063, 45087, 2048, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_207 :
    ltS66_boxOk 2 ⟨45087, 46111, 2048, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_208 :
    ltS66_boxOk 2 ⟨46111, 47135, 2048, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_209 :
    ltS66_boxOk 2 ⟨47135, 48159, 2048, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_210 :
    ltS66_boxOk 2 ⟨48159, 49183, 2048, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_211 :
    ltS66_boxOk 2 ⟨49183, 51231, 2048, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_212 :
    ltS66_boxOk 2 ⟨51231, 53279, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_213 :
    ltS66_boxOk 2 ⟨53279, 55327, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_214 :
    ltS66_boxOk 2 ⟨55327, 57375, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_215 :
    ltS66_boxOk 2 ⟨57375, 59423, 2048, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_216 :
    ltS66_boxOk 2 ⟨59423, 61471, 2048, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_217 :
    ltS66_boxOk 2 ⟨61471, 63519, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_218 :
    ltS66_boxOk 2 ⟨63519, 65567, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_219 :
    ltS66_boxOk 2 ⟨65567, 67615, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_220 :
    ltS66_boxOk 2 ⟨67615, 69663, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_221 :
    ltS66_boxOk 2 ⟨69663, 71711, 2048, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_222 :
    ltS66_boxOk 2 ⟨71711, 73759, 2048, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_223 :
    ltS66_boxOk 2 ⟨73759, 75807, 2048, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_224 :
    ltS66_boxOk 2 ⟨75807, 77855, 2048, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_225 :
    ltS66_boxOk 2 ⟨77855, 81951, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_226 :
    ltS66_boxOk 2 ⟨81951, 86047, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_227 :
    ltS66_boxOk 2 ⟨86047, 90143, 2048, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_228 :
    ltS66_boxOk 2 ⟨90143, 94239, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_229 :
    ltS66_boxOk 2 ⟨94239, 98335, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_230 :
    ltS66_boxOk 2 ⟨98335, 102431, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_231 :
    ltS66_boxOk 2 ⟨102431, 106527, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_232 :
    ltS66_boxOk 2 ⟨106527, 110623, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_233 :
    ltS66_boxOk 2 ⟨110623, 114719, 2048, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_234 :
    ltS66_boxOk 2 ⟨229438, 237599, 4096, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_235 :
    ltS66_boxOk 2 ⟨237599, 245760, 4096, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp2_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      2 60 1
      11007 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      2 60 1
      3 1 (ltS66_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_59 <|
  hr
private theorem ltS66_sp2_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      2 60 1
      13855 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      2 60 1
      11007 2048 (ltS66_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_119 <|
  hr
private theorem ltS66_sp2_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      2 60 1
      25631 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      2 60 1
      13855 2048 (ltS66_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_179 <|
  hr
private theorem ltS66_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      2 60 1
      25631 2048 ltS66_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp2_235 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS66_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      2 60 1
      3 1 ltS66_sp2_boxes = true :=
  ltS66_sp2_ok_s0 <|
  ltS66_sp2_ok_s1 <|
  ltS66_sp2_ok_s2 <|
  ltS66_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
