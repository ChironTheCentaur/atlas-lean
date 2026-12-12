/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baCore

/-!
# Single Spin Chunk 3 for `[0.50178125, 0.501828125] x [1.09, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS1baa1ba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1baa1ba_sp8_0 :
    ltS1baa1ba_boxOk 8 ⟨9216, 9217, 1024, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_1 :
    ltS1baa1ba_boxOk 8 ⟨9217, 9219, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_2 :
    ltS1baa1ba_boxOk 8 ⟨9219, 9223, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_3 :
    ltS1baa1ba_boxOk 8 ⟨9223, 9231, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_4 :
    ltS1baa1ba_boxOk 8 ⟨9231, 9239, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_5 :
    ltS1baa1ba_boxOk 8 ⟨9239, 9247, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_6 :
    ltS1baa1ba_boxOk 8 ⟨9247, 9263, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_7 :
    ltS1baa1ba_boxOk 8 ⟨9263, 9279, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_8 :
    ltS1baa1ba_boxOk 8 ⟨9279, 9295, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_9 :
    ltS1baa1ba_boxOk 8 ⟨9295, 9311, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_10 :
    ltS1baa1ba_boxOk 8 ⟨9311, 9327, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_11 :
    ltS1baa1ba_boxOk 8 ⟨9327, 9343, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_12 :
    ltS1baa1ba_boxOk 8 ⟨9343, 9359, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_13 :
    ltS1baa1ba_boxOk 8 ⟨9359, 9375, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_14 :
    ltS1baa1ba_boxOk 8 ⟨9375, 9391, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_15 :
    ltS1baa1ba_boxOk 8 ⟨9391, 9407, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_16 :
    ltS1baa1ba_boxOk 8 ⟨9407, 9423, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_17 :
    ltS1baa1ba_boxOk 8 ⟨9423, 9455, 1024, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_18 :
    ltS1baa1ba_boxOk 8 ⟨9455, 9487, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_19 :
    ltS1baa1ba_boxOk 8 ⟨9487, 9519, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_20 :
    ltS1baa1ba_boxOk 8 ⟨9519, 9551, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_21 :
    ltS1baa1ba_boxOk 8 ⟨9551, 9583, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_22 :
    ltS1baa1ba_boxOk 8 ⟨9583, 9615, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_23 :
    ltS1baa1ba_boxOk 8 ⟨9615, 9647, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_24 :
    ltS1baa1ba_boxOk 8 ⟨9647, 9679, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_25 :
    ltS1baa1ba_boxOk 8 ⟨9679, 9711, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_26 :
    ltS1baa1ba_boxOk 8 ⟨9711, 9743, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_27 :
    ltS1baa1ba_boxOk 8 ⟨9743, 9775, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_28 :
    ltS1baa1ba_boxOk 8 ⟨9775, 9807, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_29 :
    ltS1baa1ba_boxOk 8 ⟨9807, 9839, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_30 :
    ltS1baa1ba_boxOk 8 ⟨9839, 9871, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_31 :
    ltS1baa1ba_boxOk 8 ⟨9871, 9903, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_32 :
    ltS1baa1ba_boxOk 8 ⟨9903, 9935, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_33 :
    ltS1baa1ba_boxOk 8 ⟨9935, 9967, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_34 :
    ltS1baa1ba_boxOk 8 ⟨9967, 9999, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_35 :
    ltS1baa1ba_boxOk 8 ⟨9999, 10031, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_36 :
    ltS1baa1ba_boxOk 8 ⟨10031, 10063, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_37 :
    ltS1baa1ba_boxOk 8 ⟨10063, 10095, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_38 :
    ltS1baa1ba_boxOk 8 ⟨10095, 10127, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_39 :
    ltS1baa1ba_boxOk 8 ⟨10127, 10159, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_40 :
    ltS1baa1ba_boxOk 8 ⟨10159, 10191, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_41 :
    ltS1baa1ba_boxOk 8 ⟨10191, 10223, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_42 :
    ltS1baa1ba_boxOk 8 ⟨10223, 10255, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_43 :
    ltS1baa1ba_boxOk 8 ⟨10255, 10287, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_44 :
    ltS1baa1ba_boxOk 8 ⟨10287, 10319, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_45 :
    ltS1baa1ba_boxOk 8 ⟨10319, 10351, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_46 :
    ltS1baa1ba_boxOk 8 ⟨10351, 10383, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_47 :
    ltS1baa1ba_boxOk 8 ⟨10383, 10415, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_48 :
    ltS1baa1ba_boxOk 8 ⟨10415, 10447, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_49 :
    ltS1baa1ba_boxOk 8 ⟨10447, 10479, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_50 :
    ltS1baa1ba_boxOk 8 ⟨10479, 10511, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_51 :
    ltS1baa1ba_boxOk 8 ⟨10511, 10543, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_52 :
    ltS1baa1ba_boxOk 8 ⟨10543, 10575, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_53 :
    ltS1baa1ba_boxOk 8 ⟨10575, 10607, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_54 :
    ltS1baa1ba_boxOk 8 ⟨10607, 10639, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_55 :
    ltS1baa1ba_boxOk 8 ⟨10639, 10671, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_56 :
    ltS1baa1ba_boxOk 8 ⟨10671, 10703, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_57 :
    ltS1baa1ba_boxOk 8 ⟨10703, 10735, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_58 :
    ltS1baa1ba_boxOk 8 ⟨10735, 10767, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_59 :
    ltS1baa1ba_boxOk 8 ⟨10767, 10799, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_60 :
    ltS1baa1ba_boxOk 8 ⟨10799, 10831, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_61 :
    ltS1baa1ba_boxOk 8 ⟨10831, 10863, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_62 :
    ltS1baa1ba_boxOk 8 ⟨10863, 10895, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_63 :
    ltS1baa1ba_boxOk 8 ⟨10895, 10927, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_64 :
    ltS1baa1ba_boxOk 8 ⟨10927, 10959, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_65 :
    ltS1baa1ba_boxOk 8 ⟨10959, 10991, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_66 :
    ltS1baa1ba_boxOk 8 ⟨10991, 11023, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_67 :
    ltS1baa1ba_boxOk 8 ⟨11023, 11055, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_68 :
    ltS1baa1ba_boxOk 8 ⟨11055, 11087, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_69 :
    ltS1baa1ba_boxOk 8 ⟨11087, 11119, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_70 :
    ltS1baa1ba_boxOk 8 ⟨11119, 11151, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_71 :
    ltS1baa1ba_boxOk 8 ⟨11151, 11183, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_72 :
    ltS1baa1ba_boxOk 8 ⟨11183, 11215, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_73 :
    ltS1baa1ba_boxOk 8 ⟨11215, 11247, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_74 :
    ltS1baa1ba_boxOk 8 ⟨11247, 11279, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_75 :
    ltS1baa1ba_boxOk 8 ⟨11279, 11311, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_76 :
    ltS1baa1ba_boxOk 8 ⟨11311, 11343, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_77 :
    ltS1baa1ba_boxOk 8 ⟨11343, 11375, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_78 :
    ltS1baa1ba_boxOk 8 ⟨11375, 11407, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_79 :
    ltS1baa1ba_boxOk 8 ⟨11407, 11439, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_80 :
    ltS1baa1ba_boxOk 8 ⟨11439, 11471, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_81 :
    ltS1baa1ba_boxOk 8 ⟨11471, 11503, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_82 :
    ltS1baa1ba_boxOk 8 ⟨11503, 11535, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_83 :
    ltS1baa1ba_boxOk 8 ⟨11535, 11567, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_84 :
    ltS1baa1ba_boxOk 8 ⟨11567, 11599, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_85 :
    ltS1baa1ba_boxOk 8 ⟨11599, 11631, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_86 :
    ltS1baa1ba_boxOk 8 ⟨11631, 11663, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_87 :
    ltS1baa1ba_boxOk 8 ⟨11663, 11695, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_88 :
    ltS1baa1ba_boxOk 8 ⟨11695, 11727, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_89 :
    ltS1baa1ba_boxOk 8 ⟨11727, 11759, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_90 :
    ltS1baa1ba_boxOk 8 ⟨11759, 11791, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_91 :
    ltS1baa1ba_boxOk 8 ⟨11791, 11823, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_92 :
    ltS1baa1ba_boxOk 8 ⟨11823, 11887, 1024, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_93 :
    ltS1baa1ba_boxOk 8 ⟨11887, 11951, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_94 :
    ltS1baa1ba_boxOk 8 ⟨11951, 12015, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_95 :
    ltS1baa1ba_boxOk 8 ⟨12015, 12079, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_96 :
    ltS1baa1ba_boxOk 8 ⟨12079, 12143, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_97 :
    ltS1baa1ba_boxOk 8 ⟨12143, 12207, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_98 :
    ltS1baa1ba_boxOk 8 ⟨12207, 12271, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_99 :
    ltS1baa1ba_boxOk 8 ⟨12271, 12335, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_100 :
    ltS1baa1ba_boxOk 8 ⟨12335, 12399, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_101 :
    ltS1baa1ba_boxOk 8 ⟨12399, 12463, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_102 :
    ltS1baa1ba_boxOk 8 ⟨12463, 12527, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_103 :
    ltS1baa1ba_boxOk 8 ⟨12527, 12591, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_104 :
    ltS1baa1ba_boxOk 8 ⟨12591, 12655, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_105 :
    ltS1baa1ba_boxOk 8 ⟨12655, 12719, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_106 :
    ltS1baa1ba_boxOk 8 ⟨12719, 12783, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_107 :
    ltS1baa1ba_boxOk 8 ⟨12783, 12847, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_108 :
    ltS1baa1ba_boxOk 8 ⟨12847, 12975, 1024, 29, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_109 :
    ltS1baa1ba_boxOk 8 ⟨12975, 13103, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_110 :
    ltS1baa1ba_boxOk 8 ⟨13103, 13231, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_111 :
    ltS1baa1ba_boxOk 8 ⟨13231, 13359, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_112 :
    ltS1baa1ba_boxOk 8 ⟨13359, 13487, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_113 :
    ltS1baa1ba_boxOk 8 ⟨13487, 13615, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_114 :
    ltS1baa1ba_boxOk 8 ⟨13615, 13743, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_115 :
    ltS1baa1ba_boxOk 8 ⟨13743, 13871, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_116 :
    ltS1baa1ba_boxOk 8 ⟨13871, 13999, 1024, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_117 :
    ltS1baa1ba_boxOk 8 ⟨13999, 14127, 1024, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_118 :
    ltS1baa1ba_boxOk 8 ⟨14127, 14255, 1024, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_119 :
    ltS1baa1ba_boxOk 8 ⟨14255, 14383, 1024, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_120 :
    ltS1baa1ba_boxOk 8 ⟨14383, 14511, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_121 :
    ltS1baa1ba_boxOk 8 ⟨14511, 14639, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_122 :
    ltS1baa1ba_boxOk 8 ⟨14639, 14767, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_123 :
    ltS1baa1ba_boxOk 8 ⟨14767, 15023, 1024, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_124 :
    ltS1baa1ba_boxOk 8 ⟨15023, 15279, 1024, 28, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_125 :
    ltS1baa1ba_boxOk 8 ⟨15279, 15535, 1024, 28, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_126 :
    ltS1baa1ba_boxOk 8 ⟨15535, 15791, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_127 :
    ltS1baa1ba_boxOk 8 ⟨15791, 16047, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_128 :
    ltS1baa1ba_boxOk 8 ⟨16047, 16303, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_129 :
    ltS1baa1ba_boxOk 8 ⟨16303, 16559, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_130 :
    ltS1baa1ba_boxOk 8 ⟨16559, 16815, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_131 :
    ltS1baa1ba_boxOk 8 ⟨16815, 17071, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_132 :
    ltS1baa1ba_boxOk 8 ⟨17071, 17327, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_133 :
    ltS1baa1ba_boxOk 8 ⟨17327, 17583, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_134 :
    ltS1baa1ba_boxOk 8 ⟨17583, 17839, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_135 :
    ltS1baa1ba_boxOk 8 ⟨17839, 18095, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_136 :
    ltS1baa1ba_boxOk 8 ⟨18095, 18607, 1024, 27, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_137 :
    ltS1baa1ba_boxOk 8 ⟨18607, 19119, 1024, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_138 :
    ltS1baa1ba_boxOk 8 ⟨19119, 19631, 1024, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_139 :
    ltS1baa1ba_boxOk 8 ⟨19631, 20143, 1024, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_140 :
    ltS1baa1ba_boxOk 8 ⟨20143, 20655, 1024, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_141 :
    ltS1baa1ba_boxOk 8 ⟨20655, 21167, 1024, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_142 :
    ltS1baa1ba_boxOk 8 ⟨21167, 21679, 1024, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_143 :
    ltS1baa1ba_boxOk 8 ⟨21679, 22191, 1024, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_144 :
    ltS1baa1ba_boxOk 8 ⟨22191, 22703, 1024, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_145 :
    ltS1baa1ba_boxOk 8 ⟨22703, 23215, 1024, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_146 :
    ltS1baa1ba_boxOk 8 ⟨23215, 23727, 1024, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_147 :
    ltS1baa1ba_boxOk 8 ⟨23727, 24239, 1024, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_148 :
    ltS1baa1ba_boxOk 8 ⟨24239, 25263, 1024, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_149 :
    ltS1baa1ba_boxOk 8 ⟨25263, 26287, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_150 :
    ltS1baa1ba_boxOk 8 ⟨26287, 27311, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_151 :
    ltS1baa1ba_boxOk 8 ⟨27311, 28335, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_152 :
    ltS1baa1ba_boxOk 8 ⟨28335, 29359, 1024, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_153 :
    ltS1baa1ba_boxOk 8 ⟨29359, 30383, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_154 :
    ltS1baa1ba_boxOk 8 ⟨30383, 31407, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_155 :
    ltS1baa1ba_boxOk 8 ⟨31407, 32431, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_156 :
    ltS1baa1ba_boxOk 8 ⟨32431, 33455, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_157 :
    ltS1baa1ba_boxOk 8 ⟨33455, 34479, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_158 :
    ltS1baa1ba_boxOk 8 ⟨34479, 35503, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_159 :
    ltS1baa1ba_boxOk 8 ⟨35503, 37551, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_160 :
    ltS1baa1ba_boxOk 8 ⟨37551, 39599, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_161 :
    ltS1baa1ba_boxOk 8 ⟨39599, 41647, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_162 :
    ltS1baa1ba_boxOk 8 ⟨41647, 43695, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_163 :
    ltS1baa1ba_boxOk 8 ⟨43695, 45743, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_164 :
    ltS1baa1ba_boxOk 8 ⟨45743, 47791, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_165 :
    ltS1baa1ba_boxOk 8 ⟨47791, 49839, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_166 :
    ltS1baa1ba_boxOk 8 ⟨49839, 51887, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_167 :
    ltS1baa1ba_boxOk 8 ⟨51887, 53935, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_168 :
    ltS1baa1ba_boxOk 8 ⟨53935, 55983, 1024, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_169 :
    ltS1baa1ba_boxOk 8 ⟨55983, 58031, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_170 :
    ltS1baa1ba_boxOk 8 ⟨58031, 62127, 1024, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_171 :
    ltS1baa1ba_boxOk 8 ⟨62127, 66223, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_172 :
    ltS1baa1ba_boxOk 8 ⟨132446, 137903, 2048, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_173 :
    ltS1baa1ba_boxOk 8 ⟨137903, 143360, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      8 70 1
      10799 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      8 70 1
      9 1 (ltS1baa1ba_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_59 <|
  hr
private theorem ltS1baa1ba_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      8 70 1
      14383 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      8 70 1
      10799 1024 (ltS1baa1ba_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_119 <|
  hr
private theorem ltS1baa1ba_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      8 70 1
      14383 1024 ltS1baa1ba_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp8_173 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1baa1ba_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      8 70 1
      9 1 ltS1baa1ba_sp8_boxes = true :=
  ltS1baa1ba_sp8_ok_s0 <|
  ltS1baa1ba_sp8_ok_s1 <|
  ltS1baa1ba_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
