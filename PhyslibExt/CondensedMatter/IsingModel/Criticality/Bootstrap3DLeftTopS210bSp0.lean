/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210bCore

/-!
# Single Spin Chunk 0 for `[0.505980, 0.506000] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS210b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210b_sp2_0 :
    ltS210b_boxOk 2 ⟨24576, 24577, 8192, 29, 12, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_1 :
    ltS210b_boxOk 2 ⟨24577, 24579, 8192, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_2 :
    ltS210b_boxOk 2 ⟨24579, 24583, 8192, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_3 :
    ltS210b_boxOk 2 ⟨24583, 24591, 8192, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_4 :
    ltS210b_boxOk 2 ⟨24591, 24607, 8192, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_5 :
    ltS210b_boxOk 2 ⟨24607, 24639, 8192, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_6 :
    ltS210b_boxOk 2 ⟨24639, 24703, 8192, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_7 :
    ltS210b_boxOk 2 ⟨24703, 24831, 8192, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_8 :
    ltS210b_boxOk 2 ⟨24831, 25087, 8192, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_9 :
    ltS210b_boxOk 2 ⟨25087, 25343, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_10 :
    ltS210b_boxOk 2 ⟨25343, 25599, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_11 :
    ltS210b_boxOk 2 ⟨25599, 25855, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_12 :
    ltS210b_boxOk 2 ⟨25855, 26111, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_13 :
    ltS210b_boxOk 2 ⟨26111, 26367, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_14 :
    ltS210b_boxOk 2 ⟨26367, 26623, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_15 :
    ltS210b_boxOk 2 ⟨26623, 26879, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_16 :
    ltS210b_boxOk 2 ⟨26879, 27135, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_17 :
    ltS210b_boxOk 2 ⟨27135, 27391, 8192, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_18 :
    ltS210b_boxOk 2 ⟨27391, 27647, 8192, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_19 :
    ltS210b_boxOk 2 ⟨27647, 28159, 8192, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_20 :
    ltS210b_boxOk 2 ⟨28159, 28671, 8192, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_21 :
    ltS210b_boxOk 2 ⟨28671, 29183, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_22 :
    ltS210b_boxOk 2 ⟨29183, 29695, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_23 :
    ltS210b_boxOk 2 ⟨29695, 30207, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_24 :
    ltS210b_boxOk 2 ⟨30207, 30719, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_25 :
    ltS210b_boxOk 2 ⟨30719, 31231, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_26 :
    ltS210b_boxOk 2 ⟨31231, 31743, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_27 :
    ltS210b_boxOk 2 ⟨31743, 32255, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_28 :
    ltS210b_boxOk 2 ⟨32255, 32767, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_29 :
    ltS210b_boxOk 2 ⟨32767, 33279, 8192, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_30 :
    ltS210b_boxOk 2 ⟨33279, 33791, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_31 :
    ltS210b_boxOk 2 ⟨33791, 34303, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_32 :
    ltS210b_boxOk 2 ⟨34303, 34815, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_33 :
    ltS210b_boxOk 2 ⟨34815, 35327, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_34 :
    ltS210b_boxOk 2 ⟨35327, 35839, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_35 :
    ltS210b_boxOk 2 ⟨35839, 36351, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_36 :
    ltS210b_boxOk 2 ⟨36351, 36863, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_37 :
    ltS210b_boxOk 2 ⟨36863, 37119, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_38 :
    ltS210b_boxOk 2 ⟨37119, 37375, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_39 :
    ltS210b_boxOk 2 ⟨37375, 37631, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_40 :
    ltS210b_boxOk 2 ⟨37631, 37887, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_41 :
    ltS210b_boxOk 2 ⟨37887, 38143, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_42 :
    ltS210b_boxOk 2 ⟨38143, 38399, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_43 :
    ltS210b_boxOk 2 ⟨38399, 38655, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_44 :
    ltS210b_boxOk 2 ⟨38655, 38911, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_45 :
    ltS210b_boxOk 2 ⟨38911, 39167, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_46 :
    ltS210b_boxOk 2 ⟨39167, 39423, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_47 :
    ltS210b_boxOk 2 ⟨39423, 39679, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_48 :
    ltS210b_boxOk 2 ⟨39679, 39935, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_49 :
    ltS210b_boxOk 2 ⟨39935, 40191, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_50 :
    ltS210b_boxOk 2 ⟨40191, 40447, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_51 :
    ltS210b_boxOk 2 ⟨40447, 40703, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_52 :
    ltS210b_boxOk 2 ⟨40703, 40959, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_53 :
    ltS210b_boxOk 2 ⟨40959, 41215, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_54 :
    ltS210b_boxOk 2 ⟨41215, 41471, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_55 :
    ltS210b_boxOk 2 ⟨41471, 41727, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_56 :
    ltS210b_boxOk 2 ⟨41727, 41983, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_57 :
    ltS210b_boxOk 2 ⟨41983, 42239, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_58 :
    ltS210b_boxOk 2 ⟨42239, 42495, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_59 :
    ltS210b_boxOk 2 ⟨42495, 42751, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_60 :
    ltS210b_boxOk 2 ⟨42751, 43007, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_61 :
    ltS210b_boxOk 2 ⟨43007, 43263, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_62 :
    ltS210b_boxOk 2 ⟨43263, 43519, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_63 :
    ltS210b_boxOk 2 ⟨43519, 43647, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_64 :
    ltS210b_boxOk 2 ⟨43647, 43775, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_65 :
    ltS210b_boxOk 2 ⟨43775, 43903, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_66 :
    ltS210b_boxOk 2 ⟨43903, 44031, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_67 :
    ltS210b_boxOk 2 ⟨44031, 44159, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_68 :
    ltS210b_boxOk 2 ⟨44159, 44287, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_69 :
    ltS210b_boxOk 2 ⟨44287, 44415, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_70 :
    ltS210b_boxOk 2 ⟨44415, 44543, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_71 :
    ltS210b_boxOk 2 ⟨44543, 44671, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_72 :
    ltS210b_boxOk 2 ⟨44671, 44799, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_73 :
    ltS210b_boxOk 2 ⟨44799, 44927, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_74 :
    ltS210b_boxOk 2 ⟨44927, 45055, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_75 :
    ltS210b_boxOk 2 ⟨45055, 45183, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_76 :
    ltS210b_boxOk 2 ⟨45183, 45311, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_77 :
    ltS210b_boxOk 2 ⟨45311, 45439, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_78 :
    ltS210b_boxOk 2 ⟨45439, 45567, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_79 :
    ltS210b_boxOk 2 ⟨45567, 45695, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_80 :
    ltS210b_boxOk 2 ⟨45695, 45759, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_81 :
    ltS210b_boxOk 2 ⟨45759, 45823, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_82 :
    ltS210b_boxOk 2 ⟨45823, 45887, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_83 :
    ltS210b_boxOk 2 ⟨45887, 45951, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_84 :
    ltS210b_boxOk 2 ⟨45951, 46015, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_85 :
    ltS210b_boxOk 2 ⟨46015, 46079, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_86 :
    ltS210b_boxOk 2 ⟨46079, 46143, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_87 :
    ltS210b_boxOk 2 ⟨46143, 46207, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_88 :
    ltS210b_boxOk 2 ⟨46207, 46271, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_89 :
    ltS210b_boxOk 2 ⟨46271, 46335, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_90 :
    ltS210b_boxOk 2 ⟨46335, 46399, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_91 :
    ltS210b_boxOk 2 ⟨46399, 46463, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_92 :
    ltS210b_boxOk 2 ⟨46463, 46495, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_93 :
    ltS210b_boxOk 2 ⟨46495, 46527, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_94 :
    ltS210b_boxOk 2 ⟨46527, 46559, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_95 :
    ltS210b_boxOk 2 ⟨46559, 46591, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_96 :
    ltS210b_boxOk 2 ⟨46591, 46623, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_97 :
    ltS210b_boxOk 2 ⟨46623, 46655, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_98 :
    ltS210b_boxOk 2 ⟨46655, 46687, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_99 :
    ltS210b_boxOk 2 ⟨46687, 46719, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_100 :
    ltS210b_boxOk 2 ⟨46719, 46751, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_101 :
    ltS210b_boxOk 2 ⟨46751, 46783, 8192, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_102 :
    ltS210b_boxOk 2 ⟨46783, 46799, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_103 :
    ltS210b_boxOk 2 ⟨46799, 46815, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_104 :
    ltS210b_boxOk 2 ⟨46815, 46831, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_105 :
    ltS210b_boxOk 2 ⟨46831, 46847, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_106 :
    ltS210b_boxOk 2 ⟨46847, 46863, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_107 :
    ltS210b_boxOk 2 ⟨46863, 46879, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_108 :
    ltS210b_boxOk 2 ⟨46879, 46895, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_109 :
    ltS210b_boxOk 2 ⟨46895, 46911, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_110 :
    ltS210b_boxOk 2 ⟨46911, 46927, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_111 :
    ltS210b_boxOk 2 ⟨46927, 46943, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_112 :
    ltS210b_boxOk 2 ⟨46943, 46959, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_113 :
    ltS210b_boxOk 2 ⟨46959, 46975, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_114 :
    ltS210b_boxOk 2 ⟨46975, 46991, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_115 :
    ltS210b_boxOk 2 ⟨46991, 47007, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_116 :
    ltS210b_boxOk 2 ⟨47007, 47023, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_117 :
    ltS210b_boxOk 2 ⟨47023, 47039, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_118 :
    ltS210b_boxOk 2 ⟨47039, 47055, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_119 :
    ltS210b_boxOk 2 ⟨47055, 47071, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_120 :
    ltS210b_boxOk 2 ⟨47071, 47103, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_121 :
    ltS210b_boxOk 2 ⟨47103, 47135, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_122 :
    ltS210b_boxOk 2 ⟨47135, 47167, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_123 :
    ltS210b_boxOk 2 ⟨47167, 47199, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_124 :
    ltS210b_boxOk 2 ⟨47199, 47231, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_125 :
    ltS210b_boxOk 2 ⟨47231, 47263, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_126 :
    ltS210b_boxOk 2 ⟨47263, 47295, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_127 :
    ltS210b_boxOk 2 ⟨47295, 47327, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_128 :
    ltS210b_boxOk 2 ⟨47327, 47359, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_129 :
    ltS210b_boxOk 2 ⟨47359, 47423, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_130 :
    ltS210b_boxOk 2 ⟨47423, 47487, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_131 :
    ltS210b_boxOk 2 ⟨47487, 47551, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_132 :
    ltS210b_boxOk 2 ⟨47551, 47615, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_133 :
    ltS210b_boxOk 2 ⟨47615, 47679, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_134 :
    ltS210b_boxOk 2 ⟨47679, 47743, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_135 :
    ltS210b_boxOk 2 ⟨47743, 47807, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_136 :
    ltS210b_boxOk 2 ⟨47807, 47871, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_137 :
    ltS210b_boxOk 2 ⟨47871, 47935, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_138 :
    ltS210b_boxOk 2 ⟨47935, 47999, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_139 :
    ltS210b_boxOk 2 ⟨47999, 48063, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_140 :
    ltS210b_boxOk 2 ⟨48063, 48127, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_141 :
    ltS210b_boxOk 2 ⟨48127, 48191, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_142 :
    ltS210b_boxOk 2 ⟨48191, 48319, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_143 :
    ltS210b_boxOk 2 ⟨48319, 48447, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_144 :
    ltS210b_boxOk 2 ⟨48447, 48575, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_145 :
    ltS210b_boxOk 2 ⟨48575, 48703, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_146 :
    ltS210b_boxOk 2 ⟨48703, 48831, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_147 :
    ltS210b_boxOk 2 ⟨48831, 48959, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_148 :
    ltS210b_boxOk 2 ⟨48959, 49087, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_149 :
    ltS210b_boxOk 2 ⟨49087, 49215, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_150 :
    ltS210b_boxOk 2 ⟨49215, 49343, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_151 :
    ltS210b_boxOk 2 ⟨49343, 49471, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_152 :
    ltS210b_boxOk 2 ⟨49471, 49599, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_153 :
    ltS210b_boxOk 2 ⟨49599, 49727, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_154 :
    ltS210b_boxOk 2 ⟨49727, 49855, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_155 :
    ltS210b_boxOk 2 ⟨49855, 49983, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_156 :
    ltS210b_boxOk 2 ⟨49983, 50111, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_157 :
    ltS210b_boxOk 2 ⟨50111, 50239, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_158 :
    ltS210b_boxOk 2 ⟨50239, 50367, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_159 :
    ltS210b_boxOk 2 ⟨50367, 50495, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_160 :
    ltS210b_boxOk 2 ⟨50495, 50623, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_161 :
    ltS210b_boxOk 2 ⟨50623, 50879, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_162 :
    ltS210b_boxOk 2 ⟨50879, 51135, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_163 :
    ltS210b_boxOk 2 ⟨51135, 51391, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_164 :
    ltS210b_boxOk 2 ⟨51391, 51647, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_165 :
    ltS210b_boxOk 2 ⟨51647, 51903, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_166 :
    ltS210b_boxOk 2 ⟨51903, 52159, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_167 :
    ltS210b_boxOk 2 ⟨52159, 52415, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_168 :
    ltS210b_boxOk 2 ⟨52415, 52671, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_169 :
    ltS210b_boxOk 2 ⟨52671, 52927, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_170 :
    ltS210b_boxOk 2 ⟨52927, 53183, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_171 :
    ltS210b_boxOk 2 ⟨53183, 53439, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_172 :
    ltS210b_boxOk 2 ⟨53439, 53695, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_173 :
    ltS210b_boxOk 2 ⟨53695, 53951, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_174 :
    ltS210b_boxOk 2 ⟨53951, 54207, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_175 :
    ltS210b_boxOk 2 ⟨54207, 54463, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_176 :
    ltS210b_boxOk 2 ⟨54463, 54719, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_177 :
    ltS210b_boxOk 2 ⟨54719, 54975, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_178 :
    ltS210b_boxOk 2 ⟨54975, 55231, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_179 :
    ltS210b_boxOk 2 ⟨55231, 55487, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_180 :
    ltS210b_boxOk 2 ⟨55487, 55743, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_181 :
    ltS210b_boxOk 2 ⟨55743, 55999, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_182 :
    ltS210b_boxOk 2 ⟨55999, 56255, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_183 :
    ltS210b_boxOk 2 ⟨56255, 56511, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_184 :
    ltS210b_boxOk 2 ⟨56511, 56767, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_185 :
    ltS210b_boxOk 2 ⟨56767, 57023, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_186 :
    ltS210b_boxOk 2 ⟨57023, 57279, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_187 :
    ltS210b_boxOk 2 ⟨57279, 57535, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_188 :
    ltS210b_boxOk 2 ⟨57535, 57791, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_189 :
    ltS210b_boxOk 2 ⟨57791, 58047, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_190 :
    ltS210b_boxOk 2 ⟨58047, 58303, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_191 :
    ltS210b_boxOk 2 ⟨58303, 58559, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_192 :
    ltS210b_boxOk 2 ⟨58559, 58815, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_193 :
    ltS210b_boxOk 2 ⟨58815, 59071, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_194 :
    ltS210b_boxOk 2 ⟨59071, 59327, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_195 :
    ltS210b_boxOk 2 ⟨59327, 59583, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_196 :
    ltS210b_boxOk 2 ⟨59583, 59839, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_197 :
    ltS210b_boxOk 2 ⟨59839, 60095, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_198 :
    ltS210b_boxOk 2 ⟨60095, 60351, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_199 :
    ltS210b_boxOk 2 ⟨60351, 60863, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_200 :
    ltS210b_boxOk 2 ⟨60863, 61375, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_201 :
    ltS210b_boxOk 2 ⟨61375, 61887, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_202 :
    ltS210b_boxOk 2 ⟨61887, 62399, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_203 :
    ltS210b_boxOk 2 ⟨62399, 62911, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_204 :
    ltS210b_boxOk 2 ⟨62911, 63423, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_205 :
    ltS210b_boxOk 2 ⟨63423, 63935, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_206 :
    ltS210b_boxOk 2 ⟨63935, 64447, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_207 :
    ltS210b_boxOk 2 ⟨64447, 64959, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_208 :
    ltS210b_boxOk 2 ⟨64959, 65471, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_209 :
    ltS210b_boxOk 2 ⟨65471, 65983, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_210 :
    ltS210b_boxOk 2 ⟨65983, 66495, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_211 :
    ltS210b_boxOk 2 ⟨66495, 67007, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_212 :
    ltS210b_boxOk 2 ⟨67007, 67519, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_213 :
    ltS210b_boxOk 2 ⟨67519, 68031, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_214 :
    ltS210b_boxOk 2 ⟨68031, 68543, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_215 :
    ltS210b_boxOk 2 ⟨68543, 69055, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_216 :
    ltS210b_boxOk 2 ⟨69055, 69567, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_217 :
    ltS210b_boxOk 2 ⟨69567, 70079, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_218 :
    ltS210b_boxOk 2 ⟨70079, 70591, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_219 :
    ltS210b_boxOk 2 ⟨70591, 71103, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_220 :
    ltS210b_boxOk 2 ⟨71103, 71615, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_221 :
    ltS210b_boxOk 2 ⟨71615, 72127, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_222 :
    ltS210b_boxOk 2 ⟨72127, 72639, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_223 :
    ltS210b_boxOk 2 ⟨72639, 73151, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_224 :
    ltS210b_boxOk 2 ⟨73151, 73663, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_225 :
    ltS210b_boxOk 2 ⟨73663, 74175, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_226 :
    ltS210b_boxOk 2 ⟨74175, 74687, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_227 :
    ltS210b_boxOk 2 ⟨74687, 75199, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_228 :
    ltS210b_boxOk 2 ⟨75199, 75711, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_229 :
    ltS210b_boxOk 2 ⟨75711, 76223, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_230 :
    ltS210b_boxOk 2 ⟨76223, 76479, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_231 :
    ltS210b_boxOk 2 ⟨76479, 76735, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_232 :
    ltS210b_boxOk 2 ⟨76735, 76991, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_233 :
    ltS210b_boxOk 2 ⟨76991, 77247, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_234 :
    ltS210b_boxOk 2 ⟨77247, 77503, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_235 :
    ltS210b_boxOk 2 ⟨77503, 77759, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_236 :
    ltS210b_boxOk 2 ⟨77759, 78015, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_237 :
    ltS210b_boxOk 2 ⟨78015, 78271, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_238 :
    ltS210b_boxOk 2 ⟨78271, 78527, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_239 :
    ltS210b_boxOk 2 ⟨78527, 78783, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_240 :
    ltS210b_boxOk 2 ⟨78783, 79039, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_241 :
    ltS210b_boxOk 2 ⟨79039, 79295, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_242 :
    ltS210b_boxOk 2 ⟨79295, 79551, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_243 :
    ltS210b_boxOk 2 ⟨79551, 79807, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_244 :
    ltS210b_boxOk 2 ⟨79807, 80063, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_245 :
    ltS210b_boxOk 2 ⟨80063, 80319, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_246 :
    ltS210b_boxOk 2 ⟨80319, 80575, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_247 :
    ltS210b_boxOk 2 ⟨80575, 80831, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_248 :
    ltS210b_boxOk 2 ⟨80831, 81087, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_249 :
    ltS210b_boxOk 2 ⟨81087, 81343, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_250 :
    ltS210b_boxOk 2 ⟨81343, 81599, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_251 :
    ltS210b_boxOk 2 ⟨81599, 81855, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_252 :
    ltS210b_boxOk 2 ⟨81855, 82111, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_253 :
    ltS210b_boxOk 2 ⟨82111, 82367, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_254 :
    ltS210b_boxOk 2 ⟨82367, 82623, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_255 :
    ltS210b_boxOk 2 ⟨82623, 82879, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_256 :
    ltS210b_boxOk 2 ⟨82879, 83135, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_257 :
    ltS210b_boxOk 2 ⟨83135, 83391, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_258 :
    ltS210b_boxOk 2 ⟨83391, 83647, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_259 :
    ltS210b_boxOk 2 ⟨83647, 83903, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_260 :
    ltS210b_boxOk 2 ⟨83903, 84159, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_261 :
    ltS210b_boxOk 2 ⟨84159, 84415, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_262 :
    ltS210b_boxOk 2 ⟨84415, 84671, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_263 :
    ltS210b_boxOk 2 ⟨84671, 84927, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_264 :
    ltS210b_boxOk 2 ⟨84927, 85183, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_265 :
    ltS210b_boxOk 2 ⟨85183, 85439, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_266 :
    ltS210b_boxOk 2 ⟨85439, 85695, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_267 :
    ltS210b_boxOk 2 ⟨85695, 85951, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_268 :
    ltS210b_boxOk 2 ⟨85951, 86207, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_269 :
    ltS210b_boxOk 2 ⟨86207, 86463, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_270 :
    ltS210b_boxOk 2 ⟨86463, 86719, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_271 :
    ltS210b_boxOk 2 ⟨86719, 86975, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_272 :
    ltS210b_boxOk 2 ⟨86975, 87231, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_273 :
    ltS210b_boxOk 2 ⟨87231, 87487, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_274 :
    ltS210b_boxOk 2 ⟨87487, 87743, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_275 :
    ltS210b_boxOk 2 ⟨87743, 87999, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_276 :
    ltS210b_boxOk 2 ⟨87999, 88255, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_277 :
    ltS210b_boxOk 2 ⟨88255, 88511, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_278 :
    ltS210b_boxOk 2 ⟨88511, 88767, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_279 :
    ltS210b_boxOk 2 ⟨88767, 89023, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_280 :
    ltS210b_boxOk 2 ⟨89023, 89279, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_281 :
    ltS210b_boxOk 2 ⟨89279, 89535, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_282 :
    ltS210b_boxOk 2 ⟨89535, 89791, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_283 :
    ltS210b_boxOk 2 ⟨89791, 90047, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_284 :
    ltS210b_boxOk 2 ⟨90047, 90303, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_285 :
    ltS210b_boxOk 2 ⟨90303, 90559, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_286 :
    ltS210b_boxOk 2 ⟨90559, 90815, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_287 :
    ltS210b_boxOk 2 ⟨90815, 91071, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_288 :
    ltS210b_boxOk 2 ⟨91071, 91327, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_289 :
    ltS210b_boxOk 2 ⟨91327, 91583, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_290 :
    ltS210b_boxOk 2 ⟨91583, 91839, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_291 :
    ltS210b_boxOk 2 ⟨91839, 92095, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_292 :
    ltS210b_boxOk 2 ⟨92095, 92351, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_293 :
    ltS210b_boxOk 2 ⟨92351, 92607, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_294 :
    ltS210b_boxOk 2 ⟨92607, 92863, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_295 :
    ltS210b_boxOk 2 ⟨92863, 93119, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_296 :
    ltS210b_boxOk 2 ⟨93119, 93375, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_297 :
    ltS210b_boxOk 2 ⟨93375, 93631, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_298 :
    ltS210b_boxOk 2 ⟨93631, 93887, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_299 :
    ltS210b_boxOk 2 ⟨93887, 94143, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_300 :
    ltS210b_boxOk 2 ⟨94143, 94399, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_301 :
    ltS210b_boxOk 2 ⟨94399, 94655, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_302 :
    ltS210b_boxOk 2 ⟨94655, 94911, 8192, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_303 :
    ltS210b_boxOk 2 ⟨94911, 95423, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_304 :
    ltS210b_boxOk 2 ⟨95423, 95935, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_305 :
    ltS210b_boxOk 2 ⟨95935, 96447, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_306 :
    ltS210b_boxOk 2 ⟨96447, 96959, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_307 :
    ltS210b_boxOk 2 ⟨96959, 97471, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_308 :
    ltS210b_boxOk 2 ⟨97471, 97983, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_309 :
    ltS210b_boxOk 2 ⟨97983, 98495, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_310 :
    ltS210b_boxOk 2 ⟨98495, 99007, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_311 :
    ltS210b_boxOk 2 ⟨99007, 99519, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_312 :
    ltS210b_boxOk 2 ⟨99519, 100031, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_313 :
    ltS210b_boxOk 2 ⟨100031, 100543, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_314 :
    ltS210b_boxOk 2 ⟨100543, 101055, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_315 :
    ltS210b_boxOk 2 ⟨101055, 101567, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_316 :
    ltS210b_boxOk 2 ⟨101567, 102079, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_317 :
    ltS210b_boxOk 2 ⟨102079, 102591, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_318 :
    ltS210b_boxOk 2 ⟨102591, 103103, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_319 :
    ltS210b_boxOk 2 ⟨103103, 103615, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_320 :
    ltS210b_boxOk 2 ⟨103615, 104127, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_321 :
    ltS210b_boxOk 2 ⟨104127, 104639, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_322 :
    ltS210b_boxOk 2 ⟨104639, 105151, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_323 :
    ltS210b_boxOk 2 ⟨105151, 105663, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_324 :
    ltS210b_boxOk 2 ⟨105663, 106175, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_325 :
    ltS210b_boxOk 2 ⟨106175, 106687, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_326 :
    ltS210b_boxOk 2 ⟨106687, 107711, 8192, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_327 :
    ltS210b_boxOk 2 ⟨107711, 108735, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_328 :
    ltS210b_boxOk 2 ⟨108735, 109759, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_329 :
    ltS210b_boxOk 2 ⟨109759, 110783, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_330 :
    ltS210b_boxOk 2 ⟨110783, 111807, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_331 :
    ltS210b_boxOk 2 ⟨111807, 112831, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_332 :
    ltS210b_boxOk 2 ⟨112831, 113855, 8192, 24, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_333 :
    ltS210b_boxOk 2 ⟨113855, 114879, 8192, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_334 :
    ltS210b_boxOk 2 ⟨114879, 115903, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_335 :
    ltS210b_boxOk 2 ⟨115903, 116927, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_336 :
    ltS210b_boxOk 2 ⟨116927, 117951, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_337 :
    ltS210b_boxOk 2 ⟨117951, 118975, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_338 :
    ltS210b_boxOk 2 ⟨118975, 119999, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_339 :
    ltS210b_boxOk 2 ⟨119999, 121023, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_340 :
    ltS210b_boxOk 2 ⟨121023, 122047, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_341 :
    ltS210b_boxOk 2 ⟨122047, 123071, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_342 :
    ltS210b_boxOk 2 ⟨123071, 124095, 8192, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_343 :
    ltS210b_boxOk 2 ⟨124095, 125119, 8192, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_344 :
    ltS210b_boxOk 2 ⟨125119, 126143, 8192, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_345 :
    ltS210b_boxOk 2 ⟨126143, 127167, 8192, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_346 :
    ltS210b_boxOk 2 ⟨127167, 128191, 8192, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_347 :
    ltS210b_boxOk 2 ⟨128191, 129215, 8192, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_348 :
    ltS210b_boxOk 2 ⟨129215, 130239, 8192, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_349 :
    ltS210b_boxOk 2 ⟨130239, 132287, 8192, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_350 :
    ltS210b_boxOk 2 ⟨132287, 134335, 8192, 22, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_351 :
    ltS210b_boxOk 2 ⟨134335, 136383, 8192, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_352 :
    ltS210b_boxOk 2 ⟨136383, 138431, 8192, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_353 :
    ltS210b_boxOk 2 ⟨138431, 140479, 8192, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_354 :
    ltS210b_boxOk 2 ⟨140479, 142527, 8192, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_355 :
    ltS210b_boxOk 2 ⟨142527, 144575, 8192, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_356 :
    ltS210b_boxOk 2 ⟨144575, 146623, 8192, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_357 :
    ltS210b_boxOk 2 ⟨146623, 148671, 8192, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_358 :
    ltS210b_boxOk 2 ⟨148671, 150719, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_359 :
    ltS210b_boxOk 2 ⟨150719, 152767, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_360 :
    ltS210b_boxOk 2 ⟨152767, 154815, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_361 :
    ltS210b_boxOk 2 ⟨154815, 156863, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_362 :
    ltS210b_boxOk 2 ⟨156863, 158911, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_363 :
    ltS210b_boxOk 2 ⟨158911, 160959, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_364 :
    ltS210b_boxOk 2 ⟨160959, 163007, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_365 :
    ltS210b_boxOk 2 ⟨163007, 165055, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_366 :
    ltS210b_boxOk 2 ⟨165055, 167103, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_367 :
    ltS210b_boxOk 2 ⟨167103, 169151, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_368 :
    ltS210b_boxOk 2 ⟨169151, 171199, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_369 :
    ltS210b_boxOk 2 ⟨171199, 173247, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_370 :
    ltS210b_boxOk 2 ⟨173247, 175295, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_371 :
    ltS210b_boxOk 2 ⟨175295, 177343, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_372 :
    ltS210b_boxOk 2 ⟨177343, 181439, 8192, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_373 :
    ltS210b_boxOk 2 ⟨181439, 185535, 8192, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_374 :
    ltS210b_boxOk 2 ⟨185535, 189631, 8192, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_375 :
    ltS210b_boxOk 2 ⟨189631, 193727, 8192, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_376 :
    ltS210b_boxOk 2 ⟨193727, 197823, 8192, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_377 :
    ltS210b_boxOk 2 ⟨197823, 201919, 8192, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_378 :
    ltS210b_boxOk 2 ⟨201919, 206015, 8192, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_379 :
    ltS210b_boxOk 2 ⟨206015, 210111, 8192, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_380 :
    ltS210b_boxOk 2 ⟨210111, 214207, 8192, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_381 :
    ltS210b_boxOk 2 ⟨214207, 218303, 8192, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_382 :
    ltS210b_boxOk 2 ⟨218303, 222399, 8192, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_383 :
    ltS210b_boxOk 2 ⟨222399, 226495, 8192, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_384 :
    ltS210b_boxOk 2 ⟨226495, 230591, 8192, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_385 :
    ltS210b_boxOk 2 ⟨230591, 234687, 8192, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_386 :
    ltS210b_boxOk 2 ⟨234687, 238783, 8192, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_387 :
    ltS210b_boxOk 2 ⟨238783, 242879, 8192, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_388 :
    ltS210b_boxOk 2 ⟨242879, 246975, 8192, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_389 :
    ltS210b_boxOk 2 ⟨246975, 251071, 8192, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_390 :
    ltS210b_boxOk 2 ⟨251071, 255167, 8192, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_391 :
    ltS210b_boxOk 2 ⟨255167, 259263, 8192, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_392 :
    ltS210b_boxOk 2 ⟨259263, 263359, 8192, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_393 :
    ltS210b_boxOk 2 ⟨263359, 267455, 8192, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_394 :
    ltS210b_boxOk 2 ⟨267455, 275647, 8192, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_395 :
    ltS210b_boxOk 2 ⟨275647, 283839, 8192, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_396 :
    ltS210b_boxOk 2 ⟨283839, 292031, 8192, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_397 :
    ltS210b_boxOk 2 ⟨292031, 300223, 8192, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_398 :
    ltS210b_boxOk 2 ⟨300223, 308415, 8192, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_399 :
    ltS210b_boxOk 2 ⟨308415, 316607, 8192, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_400 :
    ltS210b_boxOk 2 ⟨316607, 324799, 8192, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_401 :
    ltS210b_boxOk 2 ⟨324799, 332991, 8192, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_402 :
    ltS210b_boxOk 2 ⟨332991, 341183, 8192, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_403 :
    ltS210b_boxOk 2 ⟨341183, 349375, 8192, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_404 :
    ltS210b_boxOk 2 ⟨349375, 357567, 8192, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_405 :
    ltS210b_boxOk 2 ⟨357567, 365759, 8192, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_406 :
    ltS210b_boxOk 2 ⟨365759, 373951, 8192, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_407 :
    ltS210b_boxOk 2 ⟨373951, 382143, 8192, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_408 :
    ltS210b_boxOk 2 ⟨382143, 390335, 8192, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_409 :
    ltS210b_boxOk 2 ⟨390335, 398527, 8192, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_410 :
    ltS210b_boxOk 2 ⟨398527, 406719, 8192, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_411 :
    ltS210b_boxOk 2 ⟨406719, 414911, 8192, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_412 :
    ltS210b_boxOk 2 ⟨414911, 423103, 8192, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_413 :
    ltS210b_boxOk 2 ⟨423103, 431295, 8192, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_414 :
    ltS210b_boxOk 2 ⟨431295, 439487, 8192, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_415 :
    ltS210b_boxOk 2 ⟨439487, 455871, 8192, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_416 :
    ltS210b_boxOk 2 ⟨455871, 472255, 8192, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_417 :
    ltS210b_boxOk 2 ⟨944510, 963775, 16384, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_418 :
    ltS210b_boxOk 2 ⟨963775, 983040, 16384, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      42751 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      3 1 (ltS210b_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_59 <|
  hr
private theorem ltS210b_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      47071 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      42751 8192 (ltS210b_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_119 <|
  hr
private theorem ltS210b_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      55487 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      47071 8192 (ltS210b_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_179 <|
  hr
private theorem ltS210b_sp2_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      78783 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      55487 8192 (ltS210b_sp2_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_239 <|
  hr
private theorem ltS210b_sp2_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      94143 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      78783 8192 (ltS210b_sp2_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_299 <|
  hr
private theorem ltS210b_sp2_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      152767 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      94143 8192 (ltS210b_sp2_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_359 <|
  hr
private theorem ltS210b_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      152767 8192 ltS210b_sp2_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp2_418 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210b_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      2 60 1
      3 1 ltS210b_sp2_boxes = true :=
  ltS210b_sp2_ok_s0 <|
  ltS210b_sp2_ok_s1 <|
  ltS210b_sp2_ok_s2 <|
  ltS210b_sp2_ok_s3 <|
  ltS210b_sp2_ok_s4 <|
  ltS210b_sp2_ok_s5 <|
  ltS210b_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
