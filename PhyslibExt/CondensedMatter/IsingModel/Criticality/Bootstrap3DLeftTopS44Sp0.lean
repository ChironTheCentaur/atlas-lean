/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Core

/-!
# Single Spin Chunk 0 for `[0.51185, 0.51200] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS44` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS44_sp2_0 :
    ltS44_boxOk 2 ⟨6144, 6145, 2048, 29, 12, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_1 :
    ltS44_boxOk 2 ⟨6145, 6147, 2048, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_2 :
    ltS44_boxOk 2 ⟨6147, 6151, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_3 :
    ltS44_boxOk 2 ⟨6151, 6159, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_4 :
    ltS44_boxOk 2 ⟨6159, 6175, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_5 :
    ltS44_boxOk 2 ⟨6175, 6207, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_6 :
    ltS44_boxOk 2 ⟨6207, 6271, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_7 :
    ltS44_boxOk 2 ⟨6271, 6335, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_8 :
    ltS44_boxOk 2 ⟨6335, 6399, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_9 :
    ltS44_boxOk 2 ⟨6399, 6463, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_10 :
    ltS44_boxOk 2 ⟨6463, 6591, 2048, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_11 :
    ltS44_boxOk 2 ⟨6591, 6719, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_12 :
    ltS44_boxOk 2 ⟨6719, 6847, 2048, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_13 :
    ltS44_boxOk 2 ⟨6847, 6975, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_14 :
    ltS44_boxOk 2 ⟨6975, 7103, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_15 :
    ltS44_boxOk 2 ⟨7103, 7231, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_16 :
    ltS44_boxOk 2 ⟨7231, 7359, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_17 :
    ltS44_boxOk 2 ⟨7359, 7487, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_18 :
    ltS44_boxOk 2 ⟨7487, 7615, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_19 :
    ltS44_boxOk 2 ⟨7615, 7743, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_20 :
    ltS44_boxOk 2 ⟨7743, 7871, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_21 :
    ltS44_boxOk 2 ⟨7871, 7999, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_22 :
    ltS44_boxOk 2 ⟨7999, 8127, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_23 :
    ltS44_boxOk 2 ⟨8127, 8255, 2048, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_24 :
    ltS44_boxOk 2 ⟨8255, 8383, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_25 :
    ltS44_boxOk 2 ⟨8383, 8511, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_26 :
    ltS44_boxOk 2 ⟨8511, 8639, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_27 :
    ltS44_boxOk 2 ⟨8639, 8767, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_28 :
    ltS44_boxOk 2 ⟨8767, 8895, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_29 :
    ltS44_boxOk 2 ⟨8895, 9023, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_30 :
    ltS44_boxOk 2 ⟨9023, 9151, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_31 :
    ltS44_boxOk 2 ⟨9151, 9279, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_32 :
    ltS44_boxOk 2 ⟨9279, 9407, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_33 :
    ltS44_boxOk 2 ⟨9407, 9535, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_34 :
    ltS44_boxOk 2 ⟨9535, 9663, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_35 :
    ltS44_boxOk 2 ⟨9663, 9791, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_36 :
    ltS44_boxOk 2 ⟨9791, 9919, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_37 :
    ltS44_boxOk 2 ⟨9919, 10047, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_38 :
    ltS44_boxOk 2 ⟨10047, 10175, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_39 :
    ltS44_boxOk 2 ⟨10175, 10303, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_40 :
    ltS44_boxOk 2 ⟨10303, 10367, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_41 :
    ltS44_boxOk 2 ⟨10367, 10431, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_42 :
    ltS44_boxOk 2 ⟨10431, 10495, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_43 :
    ltS44_boxOk 2 ⟨10495, 10559, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_44 :
    ltS44_boxOk 2 ⟨10559, 10623, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_45 :
    ltS44_boxOk 2 ⟨10623, 10687, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_46 :
    ltS44_boxOk 2 ⟨10687, 10751, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_47 :
    ltS44_boxOk 2 ⟨10751, 10815, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_48 :
    ltS44_boxOk 2 ⟨10815, 10879, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_49 :
    ltS44_boxOk 2 ⟨10879, 10943, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_50 :
    ltS44_boxOk 2 ⟨10943, 11007, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_51 :
    ltS44_boxOk 2 ⟨11007, 11071, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_52 :
    ltS44_boxOk 2 ⟨11071, 11135, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_53 :
    ltS44_boxOk 2 ⟨11135, 11199, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_54 :
    ltS44_boxOk 2 ⟨11199, 11263, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_55 :
    ltS44_boxOk 2 ⟨11263, 11327, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_56 :
    ltS44_boxOk 2 ⟨11327, 11359, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_57 :
    ltS44_boxOk 2 ⟨11359, 11391, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_58 :
    ltS44_boxOk 2 ⟨11391, 11423, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_59 :
    ltS44_boxOk 2 ⟨11423, 11455, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_60 :
    ltS44_boxOk 2 ⟨11455, 11487, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_61 :
    ltS44_boxOk 2 ⟨11487, 11519, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_62 :
    ltS44_boxOk 2 ⟨11519, 11551, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_63 :
    ltS44_boxOk 2 ⟨11551, 11583, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_64 :
    ltS44_boxOk 2 ⟨11583, 11615, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_65 :
    ltS44_boxOk 2 ⟨11615, 11647, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_66 :
    ltS44_boxOk 2 ⟨11647, 11679, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_67 :
    ltS44_boxOk 2 ⟨11679, 11711, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_68 :
    ltS44_boxOk 2 ⟨11711, 11743, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_69 :
    ltS44_boxOk 2 ⟨11743, 11759, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_70 :
    ltS44_boxOk 2 ⟨11759, 11775, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_71 :
    ltS44_boxOk 2 ⟨11775, 11791, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_72 :
    ltS44_boxOk 2 ⟨11791, 11807, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_73 :
    ltS44_boxOk 2 ⟨11807, 11823, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_74 :
    ltS44_boxOk 2 ⟨11823, 11839, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_75 :
    ltS44_boxOk 2 ⟨11839, 11855, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_76 :
    ltS44_boxOk 2 ⟨11855, 11871, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_77 :
    ltS44_boxOk 2 ⟨11871, 11887, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_78 :
    ltS44_boxOk 2 ⟨11887, 11895, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_79 :
    ltS44_boxOk 2 ⟨11895, 11903, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_80 :
    ltS44_boxOk 2 ⟨11903, 11911, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_81 :
    ltS44_boxOk 2 ⟨11911, 11919, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_82 :
    ltS44_boxOk 2 ⟨11919, 11927, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_83 :
    ltS44_boxOk 2 ⟨11927, 11935, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_84 :
    ltS44_boxOk 2 ⟨11935, 11943, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_85 :
    ltS44_boxOk 2 ⟨11943, 11951, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_86 :
    ltS44_boxOk 2 ⟨11951, 11959, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_87 :
    ltS44_boxOk 2 ⟨11959, 11967, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_88 :
    ltS44_boxOk 2 ⟨11967, 11975, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_89 :
    ltS44_boxOk 2 ⟨11975, 11991, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_90 :
    ltS44_boxOk 2 ⟨11991, 12007, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_91 :
    ltS44_boxOk 2 ⟨12007, 12023, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_92 :
    ltS44_boxOk 2 ⟨12023, 12039, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_93 :
    ltS44_boxOk 2 ⟨12039, 12055, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_94 :
    ltS44_boxOk 2 ⟨12055, 12071, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_95 :
    ltS44_boxOk 2 ⟨12071, 12087, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_96 :
    ltS44_boxOk 2 ⟨12087, 12103, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_97 :
    ltS44_boxOk 2 ⟨12103, 12119, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_98 :
    ltS44_boxOk 2 ⟨12119, 12151, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_99 :
    ltS44_boxOk 2 ⟨12151, 12183, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_100 :
    ltS44_boxOk 2 ⟨12183, 12215, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_101 :
    ltS44_boxOk 2 ⟨12215, 12247, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_102 :
    ltS44_boxOk 2 ⟨12247, 12279, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_103 :
    ltS44_boxOk 2 ⟨12279, 12311, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_104 :
    ltS44_boxOk 2 ⟨12311, 12343, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_105 :
    ltS44_boxOk 2 ⟨12343, 12375, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_106 :
    ltS44_boxOk 2 ⟨12375, 12407, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_107 :
    ltS44_boxOk 2 ⟨12407, 12439, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_108 :
    ltS44_boxOk 2 ⟨12439, 12471, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_109 :
    ltS44_boxOk 2 ⟨12471, 12535, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_110 :
    ltS44_boxOk 2 ⟨12535, 12599, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_111 :
    ltS44_boxOk 2 ⟨12599, 12663, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_112 :
    ltS44_boxOk 2 ⟨12663, 12727, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_113 :
    ltS44_boxOk 2 ⟨12727, 12791, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_114 :
    ltS44_boxOk 2 ⟨12791, 12855, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_115 :
    ltS44_boxOk 2 ⟨12855, 12919, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_116 :
    ltS44_boxOk 2 ⟨12919, 12983, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_117 :
    ltS44_boxOk 2 ⟨12983, 13047, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_118 :
    ltS44_boxOk 2 ⟨13047, 13111, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_119 :
    ltS44_boxOk 2 ⟨13111, 13175, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_120 :
    ltS44_boxOk 2 ⟨13175, 13239, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_121 :
    ltS44_boxOk 2 ⟨13239, 13303, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_122 :
    ltS44_boxOk 2 ⟨13303, 13367, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_123 :
    ltS44_boxOk 2 ⟨13367, 13431, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_124 :
    ltS44_boxOk 2 ⟨13431, 13495, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_125 :
    ltS44_boxOk 2 ⟨13495, 13623, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_126 :
    ltS44_boxOk 2 ⟨13623, 13751, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_127 :
    ltS44_boxOk 2 ⟨13751, 13879, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_128 :
    ltS44_boxOk 2 ⟨13879, 14007, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_129 :
    ltS44_boxOk 2 ⟨14007, 14135, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_130 :
    ltS44_boxOk 2 ⟨14135, 14263, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_131 :
    ltS44_boxOk 2 ⟨14263, 14391, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_132 :
    ltS44_boxOk 2 ⟨14391, 14519, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_133 :
    ltS44_boxOk 2 ⟨14519, 14647, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_134 :
    ltS44_boxOk 2 ⟨14647, 14775, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_135 :
    ltS44_boxOk 2 ⟨14775, 14903, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_136 :
    ltS44_boxOk 2 ⟨14903, 15031, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_137 :
    ltS44_boxOk 2 ⟨15031, 15159, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_138 :
    ltS44_boxOk 2 ⟨15159, 15287, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_139 :
    ltS44_boxOk 2 ⟨15287, 15415, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_140 :
    ltS44_boxOk 2 ⟨15415, 15543, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_141 :
    ltS44_boxOk 2 ⟨15543, 15671, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_142 :
    ltS44_boxOk 2 ⟨15671, 15799, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_143 :
    ltS44_boxOk 2 ⟨15799, 15927, 2048, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_144 :
    ltS44_boxOk 2 ⟨15927, 16055, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_145 :
    ltS44_boxOk 2 ⟨16055, 16183, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_146 :
    ltS44_boxOk 2 ⟨16183, 16311, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_147 :
    ltS44_boxOk 2 ⟨16311, 16439, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_148 :
    ltS44_boxOk 2 ⟨16439, 16567, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_149 :
    ltS44_boxOk 2 ⟨16567, 16823, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_150 :
    ltS44_boxOk 2 ⟨16823, 17079, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_151 :
    ltS44_boxOk 2 ⟨17079, 17335, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_152 :
    ltS44_boxOk 2 ⟨17335, 17591, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_153 :
    ltS44_boxOk 2 ⟨17591, 17847, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_154 :
    ltS44_boxOk 2 ⟨17847, 18103, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_155 :
    ltS44_boxOk 2 ⟨18103, 18359, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_156 :
    ltS44_boxOk 2 ⟨18359, 18615, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_157 :
    ltS44_boxOk 2 ⟨18615, 18871, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_158 :
    ltS44_boxOk 2 ⟨18871, 19127, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_159 :
    ltS44_boxOk 2 ⟨19127, 19383, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_160 :
    ltS44_boxOk 2 ⟨19383, 19639, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_161 :
    ltS44_boxOk 2 ⟨19639, 19895, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_162 :
    ltS44_boxOk 2 ⟨19895, 20151, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_163 :
    ltS44_boxOk 2 ⟨20151, 20407, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_164 :
    ltS44_boxOk 2 ⟨20407, 20663, 2048, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_165 :
    ltS44_boxOk 2 ⟨20663, 20919, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_166 :
    ltS44_boxOk 2 ⟨20919, 21175, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_167 :
    ltS44_boxOk 2 ⟨21175, 21431, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_168 :
    ltS44_boxOk 2 ⟨21431, 21687, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_169 :
    ltS44_boxOk 2 ⟨21687, 21943, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_170 :
    ltS44_boxOk 2 ⟨21943, 22199, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_171 :
    ltS44_boxOk 2 ⟨22199, 22455, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_172 :
    ltS44_boxOk 2 ⟨22455, 22711, 2048, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_173 :
    ltS44_boxOk 2 ⟨22711, 23223, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_174 :
    ltS44_boxOk 2 ⟨23223, 23735, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_175 :
    ltS44_boxOk 2 ⟨23735, 24247, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_176 :
    ltS44_boxOk 2 ⟨24247, 24759, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_177 :
    ltS44_boxOk 2 ⟨24759, 25271, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_178 :
    ltS44_boxOk 2 ⟨25271, 25783, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_179 :
    ltS44_boxOk 2 ⟨25783, 26295, 2048, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_180 :
    ltS44_boxOk 2 ⟨26295, 26807, 2048, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_181 :
    ltS44_boxOk 2 ⟨26807, 27319, 2048, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_182 :
    ltS44_boxOk 2 ⟨27319, 27831, 2048, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_183 :
    ltS44_boxOk 2 ⟨27831, 28343, 2048, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_184 :
    ltS44_boxOk 2 ⟨28343, 28855, 2048, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_185 :
    ltS44_boxOk 2 ⟨28855, 29367, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_186 :
    ltS44_boxOk 2 ⟨29367, 29879, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_187 :
    ltS44_boxOk 2 ⟨29879, 30391, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_188 :
    ltS44_boxOk 2 ⟨30391, 30903, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_189 :
    ltS44_boxOk 2 ⟨30903, 31415, 2048, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_190 :
    ltS44_boxOk 2 ⟨31415, 32439, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_191 :
    ltS44_boxOk 2 ⟨32439, 33463, 2048, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_192 :
    ltS44_boxOk 2 ⟨33463, 34487, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_193 :
    ltS44_boxOk 2 ⟨34487, 35511, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_194 :
    ltS44_boxOk 2 ⟨35511, 36535, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_195 :
    ltS44_boxOk 2 ⟨36535, 37559, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_196 :
    ltS44_boxOk 2 ⟨37559, 38583, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_197 :
    ltS44_boxOk 2 ⟨38583, 39607, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_198 :
    ltS44_boxOk 2 ⟨39607, 40631, 2048, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_199 :
    ltS44_boxOk 2 ⟨40631, 41655, 2048, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_200 :
    ltS44_boxOk 2 ⟨41655, 42679, 2048, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_201 :
    ltS44_boxOk 2 ⟨42679, 43703, 2048, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_202 :
    ltS44_boxOk 2 ⟨43703, 44727, 2048, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_203 :
    ltS44_boxOk 2 ⟨44727, 46775, 2048, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_204 :
    ltS44_boxOk 2 ⟨46775, 48823, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_205 :
    ltS44_boxOk 2 ⟨48823, 50871, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_206 :
    ltS44_boxOk 2 ⟨50871, 52919, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_207 :
    ltS44_boxOk 2 ⟨52919, 54967, 2048, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_208 :
    ltS44_boxOk 2 ⟨54967, 57015, 2048, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_209 :
    ltS44_boxOk 2 ⟨57015, 59063, 2048, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_210 :
    ltS44_boxOk 2 ⟨59063, 61111, 2048, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_211 :
    ltS44_boxOk 2 ⟨61111, 63159, 2048, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_212 :
    ltS44_boxOk 2 ⟨63159, 65207, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_213 :
    ltS44_boxOk 2 ⟨65207, 67255, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_214 :
    ltS44_boxOk 2 ⟨67255, 69303, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_215 :
    ltS44_boxOk 2 ⟨69303, 73399, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_216 :
    ltS44_boxOk 2 ⟨73399, 77495, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_217 :
    ltS44_boxOk 2 ⟨77495, 81591, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_218 :
    ltS44_boxOk 2 ⟨81591, 85687, 2048, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_219 :
    ltS44_boxOk 2 ⟨85687, 89783, 2048, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_220 :
    ltS44_boxOk 2 ⟨89783, 93879, 2048, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_221 :
    ltS44_boxOk 2 ⟨93879, 97975, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_222 :
    ltS44_boxOk 2 ⟨97975, 102071, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_223 :
    ltS44_boxOk 2 ⟨102071, 106167, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_224 :
    ltS44_boxOk 2 ⟨106167, 110263, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_225 :
    ltS44_boxOk 2 ⟨110263, 114359, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_226 :
    ltS44_boxOk 2 ⟨114359, 122551, 2048, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_227 :
    ltS44_boxOk 2 ⟨122551, 122880, 2048, 1, 0, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      2 60 1
      11455 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      2 60 1
      3 1 (ltS44_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_59 <|
  hr
private theorem ltS44_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      2 60 1
      13175 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      2 60 1
      11455 2048 (ltS44_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_119 <|
  hr
private theorem ltS44_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      2 60 1
      26295 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      2 60 1
      13175 2048 (ltS44_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_179 <|
  hr
private theorem ltS44_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      2 60 1
      26295 2048 ltS44_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp2_227 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS44_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      2 60 1
      3 1 ltS44_sp2_boxes = true :=
  ltS44_sp2_ok_s0 <|
  ltS44_sp2_ok_s1 <|
  ltS44_sp2_ok_s2 <|
  ltS44_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
