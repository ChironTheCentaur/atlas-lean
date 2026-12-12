/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210bCore

/-!
# Single Spin Chunk 2 for `[0.505980, 0.506000] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS210b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210b_sp6_0 :
    ltS210b_boxOk 6 ⟨3584, 3585, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_1 :
    ltS210b_boxOk 6 ⟨3585, 3586, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_2 :
    ltS210b_boxOk 6 ⟨7172, 7173, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_3 :
    ltS210b_boxOk 6 ⟨7173, 7174, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_4 :
    ltS210b_boxOk 6 ⟨7174, 7175, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_5 :
    ltS210b_boxOk 6 ⟨7175, 7176, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_6 :
    ltS210b_boxOk 6 ⟨7176, 7177, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_7 :
    ltS210b_boxOk 6 ⟨14354, 14355, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_8 :
    ltS210b_boxOk 6 ⟨14355, 14356, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_9 :
    ltS210b_boxOk 6 ⟨14356, 14357, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_10 :
    ltS210b_boxOk 6 ⟨28714, 28715, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_11 :
    ltS210b_boxOk 6 ⟨28715, 28716, 4096, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_12 :
    ltS210b_boxOk 6 ⟨28716, 28717, 4096, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_13 :
    ltS210b_boxOk 6 ⟨57434, 57435, 8192, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_14 :
    ltS210b_boxOk 6 ⟨57435, 57436, 8192, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_15 :
    ltS210b_boxOk 6 ⟨57436, 57437, 8192, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_16 :
    ltS210b_boxOk 6 ⟨57437, 57438, 8192, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_17 :
    ltS210b_boxOk 6 ⟨57438, 57439, 8192, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_18 :
    ltS210b_boxOk 6 ⟨57439, 57441, 8192, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_19 :
    ltS210b_boxOk 6 ⟨57441, 57443, 8192, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_20 :
    ltS210b_boxOk 6 ⟨57443, 57447, 8192, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_21 :
    ltS210b_boxOk 6 ⟨57447, 57451, 8192, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_22 :
    ltS210b_boxOk 6 ⟨57451, 57455, 8192, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_23 :
    ltS210b_boxOk 6 ⟨57455, 57463, 8192, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_24 :
    ltS210b_boxOk 6 ⟨57463, 57471, 8192, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_25 :
    ltS210b_boxOk 6 ⟨57471, 57479, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_26 :
    ltS210b_boxOk 6 ⟨57479, 57487, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_27 :
    ltS210b_boxOk 6 ⟨57487, 57503, 8192, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_28 :
    ltS210b_boxOk 6 ⟨57503, 57519, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_29 :
    ltS210b_boxOk 6 ⟨57519, 57535, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_30 :
    ltS210b_boxOk 6 ⟨57535, 57551, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_31 :
    ltS210b_boxOk 6 ⟨57551, 57567, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_32 :
    ltS210b_boxOk 6 ⟨57567, 57583, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_33 :
    ltS210b_boxOk 6 ⟨57583, 57615, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_34 :
    ltS210b_boxOk 6 ⟨57615, 57647, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_35 :
    ltS210b_boxOk 6 ⟨57647, 57679, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_36 :
    ltS210b_boxOk 6 ⟨57679, 57711, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_37 :
    ltS210b_boxOk 6 ⟨57711, 57743, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_38 :
    ltS210b_boxOk 6 ⟨57743, 57775, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_39 :
    ltS210b_boxOk 6 ⟨57775, 57807, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_40 :
    ltS210b_boxOk 6 ⟨57807, 57839, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_41 :
    ltS210b_boxOk 6 ⟨57839, 57871, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_42 :
    ltS210b_boxOk 6 ⟨57871, 57935, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_43 :
    ltS210b_boxOk 6 ⟨57935, 57999, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_44 :
    ltS210b_boxOk 6 ⟨57999, 58063, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_45 :
    ltS210b_boxOk 6 ⟨58063, 58127, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_46 :
    ltS210b_boxOk 6 ⟨58127, 58191, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_47 :
    ltS210b_boxOk 6 ⟨58191, 58255, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_48 :
    ltS210b_boxOk 6 ⟨58255, 58319, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_49 :
    ltS210b_boxOk 6 ⟨58319, 58383, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_50 :
    ltS210b_boxOk 6 ⟨58383, 58447, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_51 :
    ltS210b_boxOk 6 ⟨58447, 58511, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_52 :
    ltS210b_boxOk 6 ⟨58511, 58575, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_53 :
    ltS210b_boxOk 6 ⟨58575, 58639, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_54 :
    ltS210b_boxOk 6 ⟨58639, 58703, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_55 :
    ltS210b_boxOk 6 ⟨58703, 58831, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_56 :
    ltS210b_boxOk 6 ⟨58831, 58959, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_57 :
    ltS210b_boxOk 6 ⟨58959, 59087, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_58 :
    ltS210b_boxOk 6 ⟨59087, 59215, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_59 :
    ltS210b_boxOk 6 ⟨59215, 59343, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_60 :
    ltS210b_boxOk 6 ⟨59343, 59471, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_61 :
    ltS210b_boxOk 6 ⟨59471, 59599, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_62 :
    ltS210b_boxOk 6 ⟨59599, 59727, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_63 :
    ltS210b_boxOk 6 ⟨59727, 59855, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_64 :
    ltS210b_boxOk 6 ⟨59855, 59983, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_65 :
    ltS210b_boxOk 6 ⟨59983, 60111, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_66 :
    ltS210b_boxOk 6 ⟨60111, 60239, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_67 :
    ltS210b_boxOk 6 ⟨60239, 60367, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_68 :
    ltS210b_boxOk 6 ⟨60367, 60495, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_69 :
    ltS210b_boxOk 6 ⟨60495, 60623, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_70 :
    ltS210b_boxOk 6 ⟨60623, 60751, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_71 :
    ltS210b_boxOk 6 ⟨60751, 60879, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_72 :
    ltS210b_boxOk 6 ⟨60879, 61007, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_73 :
    ltS210b_boxOk 6 ⟨61007, 61135, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_74 :
    ltS210b_boxOk 6 ⟨61135, 61263, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_75 :
    ltS210b_boxOk 6 ⟨61263, 61391, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_76 :
    ltS210b_boxOk 6 ⟨61391, 61519, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_77 :
    ltS210b_boxOk 6 ⟨61519, 61647, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_78 :
    ltS210b_boxOk 6 ⟨61647, 61775, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_79 :
    ltS210b_boxOk 6 ⟨61775, 61903, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_80 :
    ltS210b_boxOk 6 ⟨61903, 62031, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_81 :
    ltS210b_boxOk 6 ⟨62031, 62159, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_82 :
    ltS210b_boxOk 6 ⟨62159, 62287, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_83 :
    ltS210b_boxOk 6 ⟨62287, 62415, 8192, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_84 :
    ltS210b_boxOk 6 ⟨62415, 62671, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_85 :
    ltS210b_boxOk 6 ⟨62671, 62927, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_86 :
    ltS210b_boxOk 6 ⟨62927, 63183, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_87 :
    ltS210b_boxOk 6 ⟨63183, 63439, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_88 :
    ltS210b_boxOk 6 ⟨63439, 63695, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_89 :
    ltS210b_boxOk 6 ⟨63695, 63951, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_90 :
    ltS210b_boxOk 6 ⟨63951, 64207, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_91 :
    ltS210b_boxOk 6 ⟨64207, 64463, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_92 :
    ltS210b_boxOk 6 ⟨64463, 64719, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_93 :
    ltS210b_boxOk 6 ⟨64719, 64975, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_94 :
    ltS210b_boxOk 6 ⟨64975, 65231, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_95 :
    ltS210b_boxOk 6 ⟨65231, 65487, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_96 :
    ltS210b_boxOk 6 ⟨65487, 65743, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_97 :
    ltS210b_boxOk 6 ⟨65743, 65999, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_98 :
    ltS210b_boxOk 6 ⟨65999, 66255, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_99 :
    ltS210b_boxOk 6 ⟨66255, 66511, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_100 :
    ltS210b_boxOk 6 ⟨66511, 66767, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_101 :
    ltS210b_boxOk 6 ⟨66767, 67023, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_102 :
    ltS210b_boxOk 6 ⟨67023, 67279, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_103 :
    ltS210b_boxOk 6 ⟨67279, 67535, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_104 :
    ltS210b_boxOk 6 ⟨67535, 67791, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_105 :
    ltS210b_boxOk 6 ⟨67791, 68047, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_106 :
    ltS210b_boxOk 6 ⟨68047, 68303, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_107 :
    ltS210b_boxOk 6 ⟨68303, 68559, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_108 :
    ltS210b_boxOk 6 ⟨68559, 68815, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_109 :
    ltS210b_boxOk 6 ⟨68815, 69071, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_110 :
    ltS210b_boxOk 6 ⟨69071, 69327, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_111 :
    ltS210b_boxOk 6 ⟨69327, 69583, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_112 :
    ltS210b_boxOk 6 ⟨69583, 69839, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_113 :
    ltS210b_boxOk 6 ⟨69839, 70095, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_114 :
    ltS210b_boxOk 6 ⟨70095, 70351, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_115 :
    ltS210b_boxOk 6 ⟨70351, 70607, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_116 :
    ltS210b_boxOk 6 ⟨70607, 70863, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_117 :
    ltS210b_boxOk 6 ⟨70863, 71119, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_118 :
    ltS210b_boxOk 6 ⟨71119, 71247, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_119 :
    ltS210b_boxOk 6 ⟨71247, 71375, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_120 :
    ltS210b_boxOk 6 ⟨71375, 71503, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_121 :
    ltS210b_boxOk 6 ⟨71503, 71631, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_122 :
    ltS210b_boxOk 6 ⟨71631, 71759, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_123 :
    ltS210b_boxOk 6 ⟨71759, 71887, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_124 :
    ltS210b_boxOk 6 ⟨71887, 72015, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_125 :
    ltS210b_boxOk 6 ⟨72015, 72143, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_126 :
    ltS210b_boxOk 6 ⟨72143, 72271, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_127 :
    ltS210b_boxOk 6 ⟨72271, 72399, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_128 :
    ltS210b_boxOk 6 ⟨72399, 72527, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_129 :
    ltS210b_boxOk 6 ⟨72527, 72655, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_130 :
    ltS210b_boxOk 6 ⟨72655, 72783, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_131 :
    ltS210b_boxOk 6 ⟨72783, 72911, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_132 :
    ltS210b_boxOk 6 ⟨72911, 73039, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_133 :
    ltS210b_boxOk 6 ⟨73039, 73167, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_134 :
    ltS210b_boxOk 6 ⟨73167, 73295, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_135 :
    ltS210b_boxOk 6 ⟨73295, 73423, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_136 :
    ltS210b_boxOk 6 ⟨73423, 73551, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_137 :
    ltS210b_boxOk 6 ⟨73551, 73679, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_138 :
    ltS210b_boxOk 6 ⟨73679, 73807, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_139 :
    ltS210b_boxOk 6 ⟨73807, 73935, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_140 :
    ltS210b_boxOk 6 ⟨73935, 74063, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_141 :
    ltS210b_boxOk 6 ⟨74063, 74191, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_142 :
    ltS210b_boxOk 6 ⟨74191, 74319, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_143 :
    ltS210b_boxOk 6 ⟨74319, 74447, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_144 :
    ltS210b_boxOk 6 ⟨74447, 74575, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_145 :
    ltS210b_boxOk 6 ⟨74575, 74703, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_146 :
    ltS210b_boxOk 6 ⟨74703, 74831, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_147 :
    ltS210b_boxOk 6 ⟨74831, 74959, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_148 :
    ltS210b_boxOk 6 ⟨74959, 75087, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_149 :
    ltS210b_boxOk 6 ⟨75087, 75215, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_150 :
    ltS210b_boxOk 6 ⟨75215, 75343, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_151 :
    ltS210b_boxOk 6 ⟨75343, 75471, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_152 :
    ltS210b_boxOk 6 ⟨75471, 75599, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_153 :
    ltS210b_boxOk 6 ⟨75599, 75727, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_154 :
    ltS210b_boxOk 6 ⟨75727, 75855, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_155 :
    ltS210b_boxOk 6 ⟨75855, 75983, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_156 :
    ltS210b_boxOk 6 ⟨75983, 76111, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_157 :
    ltS210b_boxOk 6 ⟨76111, 76239, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_158 :
    ltS210b_boxOk 6 ⟨76239, 76367, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_159 :
    ltS210b_boxOk 6 ⟨76367, 76495, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_160 :
    ltS210b_boxOk 6 ⟨76495, 76623, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_161 :
    ltS210b_boxOk 6 ⟨76623, 76751, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_162 :
    ltS210b_boxOk 6 ⟨76751, 76879, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_163 :
    ltS210b_boxOk 6 ⟨76879, 77007, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_164 :
    ltS210b_boxOk 6 ⟨77007, 77135, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_165 :
    ltS210b_boxOk 6 ⟨77135, 77263, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_166 :
    ltS210b_boxOk 6 ⟨77263, 77391, 8192, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_167 :
    ltS210b_boxOk 6 ⟨77391, 77455, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_168 :
    ltS210b_boxOk 6 ⟨77455, 77519, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_169 :
    ltS210b_boxOk 6 ⟨77519, 77583, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_170 :
    ltS210b_boxOk 6 ⟨77583, 77647, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_171 :
    ltS210b_boxOk 6 ⟨77647, 77711, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_172 :
    ltS210b_boxOk 6 ⟨77711, 77775, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_173 :
    ltS210b_boxOk 6 ⟨77775, 77839, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_174 :
    ltS210b_boxOk 6 ⟨77839, 77903, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_175 :
    ltS210b_boxOk 6 ⟨77903, 77967, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_176 :
    ltS210b_boxOk 6 ⟨77967, 78031, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_177 :
    ltS210b_boxOk 6 ⟨78031, 78095, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_178 :
    ltS210b_boxOk 6 ⟨78095, 78159, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_179 :
    ltS210b_boxOk 6 ⟨78159, 78223, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_180 :
    ltS210b_boxOk 6 ⟨78223, 78287, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_181 :
    ltS210b_boxOk 6 ⟨78287, 78351, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_182 :
    ltS210b_boxOk 6 ⟨78351, 78415, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_183 :
    ltS210b_boxOk 6 ⟨78415, 78479, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_184 :
    ltS210b_boxOk 6 ⟨78479, 78543, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_185 :
    ltS210b_boxOk 6 ⟨78543, 78607, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_186 :
    ltS210b_boxOk 6 ⟨78607, 78671, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_187 :
    ltS210b_boxOk 6 ⟨78671, 78735, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_188 :
    ltS210b_boxOk 6 ⟨78735, 78799, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_189 :
    ltS210b_boxOk 6 ⟨78799, 78863, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_190 :
    ltS210b_boxOk 6 ⟨78863, 78927, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_191 :
    ltS210b_boxOk 6 ⟨78927, 78991, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_192 :
    ltS210b_boxOk 6 ⟨78991, 79055, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_193 :
    ltS210b_boxOk 6 ⟨79055, 79119, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_194 :
    ltS210b_boxOk 6 ⟨79119, 79183, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_195 :
    ltS210b_boxOk 6 ⟨79183, 79215, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_196 :
    ltS210b_boxOk 6 ⟨79215, 79247, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_197 :
    ltS210b_boxOk 6 ⟨79247, 79279, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_198 :
    ltS210b_boxOk 6 ⟨79279, 79311, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_199 :
    ltS210b_boxOk 6 ⟨79311, 79343, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_200 :
    ltS210b_boxOk 6 ⟨79343, 79375, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_201 :
    ltS210b_boxOk 6 ⟨79375, 79407, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_202 :
    ltS210b_boxOk 6 ⟨79407, 79439, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_203 :
    ltS210b_boxOk 6 ⟨79439, 79471, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_204 :
    ltS210b_boxOk 6 ⟨79471, 79503, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_205 :
    ltS210b_boxOk 6 ⟨79503, 79535, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_206 :
    ltS210b_boxOk 6 ⟨79535, 79567, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_207 :
    ltS210b_boxOk 6 ⟨79567, 79599, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_208 :
    ltS210b_boxOk 6 ⟨79599, 79631, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_209 :
    ltS210b_boxOk 6 ⟨79631, 79663, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_210 :
    ltS210b_boxOk 6 ⟨79663, 79695, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_211 :
    ltS210b_boxOk 6 ⟨79695, 79727, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_212 :
    ltS210b_boxOk 6 ⟨79727, 79759, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_213 :
    ltS210b_boxOk 6 ⟨79759, 79791, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_214 :
    ltS210b_boxOk 6 ⟨79791, 79823, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_215 :
    ltS210b_boxOk 6 ⟨79823, 79855, 8192, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_216 :
    ltS210b_boxOk 6 ⟨79855, 79887, 8192, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_217 :
    ltS210b_boxOk 6 ⟨79887, 79919, 8192, 26, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_218 :
    ltS210b_boxOk 6 ⟨79919, 79935, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_219 :
    ltS210b_boxOk 6 ⟨79935, 79951, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_220 :
    ltS210b_boxOk 6 ⟨79951, 79967, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_221 :
    ltS210b_boxOk 6 ⟨79967, 79983, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_222 :
    ltS210b_boxOk 6 ⟨79983, 79999, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_223 :
    ltS210b_boxOk 6 ⟨79999, 80015, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_224 :
    ltS210b_boxOk 6 ⟨80015, 80031, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_225 :
    ltS210b_boxOk 6 ⟨80031, 80047, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_226 :
    ltS210b_boxOk 6 ⟨80047, 80063, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_227 :
    ltS210b_boxOk 6 ⟨80063, 80079, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_228 :
    ltS210b_boxOk 6 ⟨80079, 80095, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_229 :
    ltS210b_boxOk 6 ⟨80095, 80111, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_230 :
    ltS210b_boxOk 6 ⟨80111, 80127, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_231 :
    ltS210b_boxOk 6 ⟨80127, 80143, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_232 :
    ltS210b_boxOk 6 ⟨80143, 80159, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_233 :
    ltS210b_boxOk 6 ⟨80159, 80175, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_234 :
    ltS210b_boxOk 6 ⟨80175, 80191, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_235 :
    ltS210b_boxOk 6 ⟨80191, 80207, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_236 :
    ltS210b_boxOk 6 ⟨80207, 80223, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_237 :
    ltS210b_boxOk 6 ⟨80223, 80239, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_238 :
    ltS210b_boxOk 6 ⟨80239, 80255, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_239 :
    ltS210b_boxOk 6 ⟨80255, 80271, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_240 :
    ltS210b_boxOk 6 ⟨80271, 80287, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_241 :
    ltS210b_boxOk 6 ⟨80287, 80303, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_242 :
    ltS210b_boxOk 6 ⟨80303, 80319, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_243 :
    ltS210b_boxOk 6 ⟨80319, 80335, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_244 :
    ltS210b_boxOk 6 ⟨80335, 80351, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_245 :
    ltS210b_boxOk 6 ⟨80351, 80383, 8192, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_246 :
    ltS210b_boxOk 6 ⟨80383, 80415, 8192, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_247 :
    ltS210b_boxOk 6 ⟨80415, 80447, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_248 :
    ltS210b_boxOk 6 ⟨80447, 80479, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_249 :
    ltS210b_boxOk 6 ⟨80479, 80511, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_250 :
    ltS210b_boxOk 6 ⟨80511, 80543, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_251 :
    ltS210b_boxOk 6 ⟨80543, 80575, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_252 :
    ltS210b_boxOk 6 ⟨80575, 80607, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_253 :
    ltS210b_boxOk 6 ⟨80607, 80639, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_254 :
    ltS210b_boxOk 6 ⟨80639, 80671, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_255 :
    ltS210b_boxOk 6 ⟨80671, 80703, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_256 :
    ltS210b_boxOk 6 ⟨80703, 80735, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_257 :
    ltS210b_boxOk 6 ⟨80735, 80767, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_258 :
    ltS210b_boxOk 6 ⟨80767, 80799, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_259 :
    ltS210b_boxOk 6 ⟨80799, 80831, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_260 :
    ltS210b_boxOk 6 ⟨80831, 80863, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_261 :
    ltS210b_boxOk 6 ⟨80863, 80895, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_262 :
    ltS210b_boxOk 6 ⟨80895, 80927, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_263 :
    ltS210b_boxOk 6 ⟨80927, 80959, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_264 :
    ltS210b_boxOk 6 ⟨80959, 80991, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_265 :
    ltS210b_boxOk 6 ⟨80991, 81023, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_266 :
    ltS210b_boxOk 6 ⟨81023, 81087, 8192, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_267 :
    ltS210b_boxOk 6 ⟨81087, 81151, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_268 :
    ltS210b_boxOk 6 ⟨81151, 81215, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_269 :
    ltS210b_boxOk 6 ⟨81215, 81279, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_270 :
    ltS210b_boxOk 6 ⟨81279, 81343, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_271 :
    ltS210b_boxOk 6 ⟨81343, 81407, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_272 :
    ltS210b_boxOk 6 ⟨81407, 81471, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_273 :
    ltS210b_boxOk 6 ⟨81471, 81535, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_274 :
    ltS210b_boxOk 6 ⟨81535, 81599, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_275 :
    ltS210b_boxOk 6 ⟨81599, 81663, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_276 :
    ltS210b_boxOk 6 ⟨81663, 81727, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_277 :
    ltS210b_boxOk 6 ⟨81727, 81791, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_278 :
    ltS210b_boxOk 6 ⟨81791, 81855, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_279 :
    ltS210b_boxOk 6 ⟨81855, 81919, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_280 :
    ltS210b_boxOk 6 ⟨81919, 81983, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_281 :
    ltS210b_boxOk 6 ⟨81983, 82047, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_282 :
    ltS210b_boxOk 6 ⟨82047, 82111, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_283 :
    ltS210b_boxOk 6 ⟨82111, 82175, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_284 :
    ltS210b_boxOk 6 ⟨82175, 82239, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_285 :
    ltS210b_boxOk 6 ⟨82239, 82303, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_286 :
    ltS210b_boxOk 6 ⟨82303, 82367, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_287 :
    ltS210b_boxOk 6 ⟨82367, 82431, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_288 :
    ltS210b_boxOk 6 ⟨82431, 82495, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_289 :
    ltS210b_boxOk 6 ⟨82495, 82559, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_290 :
    ltS210b_boxOk 6 ⟨82559, 82623, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_291 :
    ltS210b_boxOk 6 ⟨82623, 82687, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_292 :
    ltS210b_boxOk 6 ⟨82687, 82815, 8192, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_293 :
    ltS210b_boxOk 6 ⟨82815, 82943, 8192, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_294 :
    ltS210b_boxOk 6 ⟨82943, 83071, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_295 :
    ltS210b_boxOk 6 ⟨83071, 83199, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_296 :
    ltS210b_boxOk 6 ⟨83199, 83327, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_297 :
    ltS210b_boxOk 6 ⟨83327, 83455, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_298 :
    ltS210b_boxOk 6 ⟨83455, 83583, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_299 :
    ltS210b_boxOk 6 ⟨83583, 83711, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_300 :
    ltS210b_boxOk 6 ⟨83711, 83839, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_301 :
    ltS210b_boxOk 6 ⟨83839, 83967, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_302 :
    ltS210b_boxOk 6 ⟨83967, 84095, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_303 :
    ltS210b_boxOk 6 ⟨84095, 84223, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_304 :
    ltS210b_boxOk 6 ⟨84223, 84351, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_305 :
    ltS210b_boxOk 6 ⟨84351, 84479, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_306 :
    ltS210b_boxOk 6 ⟨84479, 84607, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_307 :
    ltS210b_boxOk 6 ⟨84607, 84735, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_308 :
    ltS210b_boxOk 6 ⟨84735, 84863, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_309 :
    ltS210b_boxOk 6 ⟨84863, 84991, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_310 :
    ltS210b_boxOk 6 ⟨84991, 85119, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_311 :
    ltS210b_boxOk 6 ⟨85119, 85247, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_312 :
    ltS210b_boxOk 6 ⟨85247, 85375, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_313 :
    ltS210b_boxOk 6 ⟨85375, 85503, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_314 :
    ltS210b_boxOk 6 ⟨85503, 85631, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_315 :
    ltS210b_boxOk 6 ⟨85631, 85759, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_316 :
    ltS210b_boxOk 6 ⟨85759, 85887, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_317 :
    ltS210b_boxOk 6 ⟨85887, 86015, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_318 :
    ltS210b_boxOk 6 ⟨86015, 86143, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_319 :
    ltS210b_boxOk 6 ⟨86143, 86271, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_320 :
    ltS210b_boxOk 6 ⟨86271, 86399, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_321 :
    ltS210b_boxOk 6 ⟨86399, 86527, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_322 :
    ltS210b_boxOk 6 ⟨86527, 86655, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_323 :
    ltS210b_boxOk 6 ⟨86655, 86783, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_324 :
    ltS210b_boxOk 6 ⟨86783, 86911, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_325 :
    ltS210b_boxOk 6 ⟨86911, 87039, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_326 :
    ltS210b_boxOk 6 ⟨87039, 87295, 8192, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_327 :
    ltS210b_boxOk 6 ⟨87295, 87551, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_328 :
    ltS210b_boxOk 6 ⟨87551, 87807, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_329 :
    ltS210b_boxOk 6 ⟨87807, 88063, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_330 :
    ltS210b_boxOk 6 ⟨88063, 88319, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_331 :
    ltS210b_boxOk 6 ⟨88319, 88575, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_332 :
    ltS210b_boxOk 6 ⟨88575, 88831, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_333 :
    ltS210b_boxOk 6 ⟨88831, 89087, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_334 :
    ltS210b_boxOk 6 ⟨89087, 89343, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_335 :
    ltS210b_boxOk 6 ⟨89343, 89599, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_336 :
    ltS210b_boxOk 6 ⟨89599, 89855, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_337 :
    ltS210b_boxOk 6 ⟨89855, 90111, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_338 :
    ltS210b_boxOk 6 ⟨90111, 90367, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_339 :
    ltS210b_boxOk 6 ⟨90367, 90623, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_340 :
    ltS210b_boxOk 6 ⟨90623, 90879, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_341 :
    ltS210b_boxOk 6 ⟨90879, 91135, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_342 :
    ltS210b_boxOk 6 ⟨91135, 91391, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_343 :
    ltS210b_boxOk 6 ⟨91391, 91647, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_344 :
    ltS210b_boxOk 6 ⟨91647, 91903, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_345 :
    ltS210b_boxOk 6 ⟨91903, 92159, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_346 :
    ltS210b_boxOk 6 ⟨92159, 92415, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_347 :
    ltS210b_boxOk 6 ⟨92415, 92671, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_348 :
    ltS210b_boxOk 6 ⟨92671, 92927, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_349 :
    ltS210b_boxOk 6 ⟨92927, 93183, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_350 :
    ltS210b_boxOk 6 ⟨93183, 93439, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_351 :
    ltS210b_boxOk 6 ⟨93439, 93695, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_352 :
    ltS210b_boxOk 6 ⟨93695, 93951, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_353 :
    ltS210b_boxOk 6 ⟨93951, 94207, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_354 :
    ltS210b_boxOk 6 ⟨94207, 94463, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_355 :
    ltS210b_boxOk 6 ⟨94463, 94719, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_356 :
    ltS210b_boxOk 6 ⟨94719, 94975, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_357 :
    ltS210b_boxOk 6 ⟨94975, 95231, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_358 :
    ltS210b_boxOk 6 ⟨95231, 95487, 8192, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_359 :
    ltS210b_boxOk 6 ⟨95487, 95743, 8192, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_360 :
    ltS210b_boxOk 6 ⟨95743, 95999, 8192, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_361 :
    ltS210b_boxOk 6 ⟨95999, 96255, 8192, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_362 :
    ltS210b_boxOk 6 ⟨96255, 96511, 8192, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_363 :
    ltS210b_boxOk 6 ⟨96511, 96767, 8192, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_364 :
    ltS210b_boxOk 6 ⟨96767, 97023, 8192, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_365 :
    ltS210b_boxOk 6 ⟨97023, 97535, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_366 :
    ltS210b_boxOk 6 ⟨97535, 98047, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_367 :
    ltS210b_boxOk 6 ⟨98047, 98559, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_368 :
    ltS210b_boxOk 6 ⟨98559, 99071, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_369 :
    ltS210b_boxOk 6 ⟨99071, 99583, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_370 :
    ltS210b_boxOk 6 ⟨99583, 100095, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_371 :
    ltS210b_boxOk 6 ⟨100095, 100607, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_372 :
    ltS210b_boxOk 6 ⟨100607, 101119, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_373 :
    ltS210b_boxOk 6 ⟨101119, 101631, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_374 :
    ltS210b_boxOk 6 ⟨101631, 102143, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_375 :
    ltS210b_boxOk 6 ⟨102143, 102655, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_376 :
    ltS210b_boxOk 6 ⟨102655, 103167, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_377 :
    ltS210b_boxOk 6 ⟨103167, 103679, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_378 :
    ltS210b_boxOk 6 ⟨103679, 104191, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_379 :
    ltS210b_boxOk 6 ⟨104191, 104703, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_380 :
    ltS210b_boxOk 6 ⟨104703, 105215, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_381 :
    ltS210b_boxOk 6 ⟨105215, 105727, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_382 :
    ltS210b_boxOk 6 ⟨105727, 106239, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_383 :
    ltS210b_boxOk 6 ⟨106239, 106751, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_384 :
    ltS210b_boxOk 6 ⟨106751, 107263, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_385 :
    ltS210b_boxOk 6 ⟨107263, 107775, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_386 :
    ltS210b_boxOk 6 ⟨107775, 108287, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_387 :
    ltS210b_boxOk 6 ⟨108287, 108799, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_388 :
    ltS210b_boxOk 6 ⟨108799, 109311, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_389 :
    ltS210b_boxOk 6 ⟨109311, 109823, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_390 :
    ltS210b_boxOk 6 ⟨109823, 110335, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_391 :
    ltS210b_boxOk 6 ⟨110335, 110847, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_392 :
    ltS210b_boxOk 6 ⟨110847, 111359, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_393 :
    ltS210b_boxOk 6 ⟨111359, 111871, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_394 :
    ltS210b_boxOk 6 ⟨111871, 112383, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_395 :
    ltS210b_boxOk 6 ⟨112383, 112895, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_396 :
    ltS210b_boxOk 6 ⟨112895, 113407, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_397 :
    ltS210b_boxOk 6 ⟨113407, 113919, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_398 :
    ltS210b_boxOk 6 ⟨113919, 114431, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_399 :
    ltS210b_boxOk 6 ⟨114431, 115455, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_400 :
    ltS210b_boxOk 6 ⟨115455, 116479, 8192, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_401 :
    ltS210b_boxOk 6 ⟨116479, 117503, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_402 :
    ltS210b_boxOk 6 ⟨117503, 118527, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_403 :
    ltS210b_boxOk 6 ⟨118527, 119551, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_404 :
    ltS210b_boxOk 6 ⟨119551, 120575, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_405 :
    ltS210b_boxOk 6 ⟨120575, 121599, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_406 :
    ltS210b_boxOk 6 ⟨121599, 122623, 8192, 23, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_407 :
    ltS210b_boxOk 6 ⟨122623, 123647, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_408 :
    ltS210b_boxOk 6 ⟨123647, 124671, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_409 :
    ltS210b_boxOk 6 ⟨124671, 125695, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_410 :
    ltS210b_boxOk 6 ⟨125695, 126719, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_411 :
    ltS210b_boxOk 6 ⟨126719, 127743, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_412 :
    ltS210b_boxOk 6 ⟨127743, 128767, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_413 :
    ltS210b_boxOk 6 ⟨128767, 129791, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_414 :
    ltS210b_boxOk 6 ⟨129791, 130815, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_415 :
    ltS210b_boxOk 6 ⟨130815, 131839, 8192, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_416 :
    ltS210b_boxOk 6 ⟨131839, 132863, 8192, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_417 :
    ltS210b_boxOk 6 ⟨132863, 133887, 8192, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_418 :
    ltS210b_boxOk 6 ⟨133887, 134911, 8192, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_419 :
    ltS210b_boxOk 6 ⟨134911, 135935, 8192, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_420 :
    ltS210b_boxOk 6 ⟨135935, 136959, 8192, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_421 :
    ltS210b_boxOk 6 ⟨136959, 137983, 8192, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_422 :
    ltS210b_boxOk 6 ⟨137983, 139007, 8192, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_423 :
    ltS210b_boxOk 6 ⟨139007, 140031, 8192, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_424 :
    ltS210b_boxOk 6 ⟨140031, 141055, 8192, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_425 :
    ltS210b_boxOk 6 ⟨141055, 142079, 8192, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_426 :
    ltS210b_boxOk 6 ⟨142079, 144127, 8192, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_427 :
    ltS210b_boxOk 6 ⟨144127, 146175, 8192, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_428 :
    ltS210b_boxOk 6 ⟨146175, 148223, 8192, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_429 :
    ltS210b_boxOk 6 ⟨148223, 150271, 8192, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_430 :
    ltS210b_boxOk 6 ⟨150271, 152319, 8192, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_431 :
    ltS210b_boxOk 6 ⟨152319, 154367, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_432 :
    ltS210b_boxOk 6 ⟨154367, 156415, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_433 :
    ltS210b_boxOk 6 ⟨156415, 158463, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_434 :
    ltS210b_boxOk 6 ⟨158463, 160511, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_435 :
    ltS210b_boxOk 6 ⟨160511, 162559, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_436 :
    ltS210b_boxOk 6 ⟨162559, 164607, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_437 :
    ltS210b_boxOk 6 ⟨164607, 166655, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_438 :
    ltS210b_boxOk 6 ⟨166655, 168703, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_439 :
    ltS210b_boxOk 6 ⟨168703, 170751, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_440 :
    ltS210b_boxOk 6 ⟨170751, 172799, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_441 :
    ltS210b_boxOk 6 ⟨172799, 174847, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_442 :
    ltS210b_boxOk 6 ⟨174847, 176895, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_443 :
    ltS210b_boxOk 6 ⟨176895, 178943, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_444 :
    ltS210b_boxOk 6 ⟨178943, 180991, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_445 :
    ltS210b_boxOk 6 ⟨180991, 183039, 8192, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_446 :
    ltS210b_boxOk 6 ⟨183039, 185087, 8192, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_447 :
    ltS210b_boxOk 6 ⟨185087, 187135, 8192, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_448 :
    ltS210b_boxOk 6 ⟨187135, 189183, 8192, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_449 :
    ltS210b_boxOk 6 ⟨189183, 193279, 8192, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_450 :
    ltS210b_boxOk 6 ⟨193279, 197375, 8192, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_451 :
    ltS210b_boxOk 6 ⟨197375, 201471, 8192, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_452 :
    ltS210b_boxOk 6 ⟨201471, 205567, 8192, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_453 :
    ltS210b_boxOk 6 ⟨205567, 209663, 8192, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_454 :
    ltS210b_boxOk 6 ⟨209663, 213759, 8192, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_455 :
    ltS210b_boxOk 6 ⟨213759, 217855, 8192, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_456 :
    ltS210b_boxOk 6 ⟨217855, 221951, 8192, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_457 :
    ltS210b_boxOk 6 ⟨221951, 226047, 8192, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_458 :
    ltS210b_boxOk 6 ⟨226047, 230143, 8192, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_459 :
    ltS210b_boxOk 6 ⟨230143, 234239, 8192, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_460 :
    ltS210b_boxOk 6 ⟨234239, 238335, 8192, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_461 :
    ltS210b_boxOk 6 ⟨238335, 242431, 8192, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_462 :
    ltS210b_boxOk 6 ⟨242431, 246527, 8192, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_463 :
    ltS210b_boxOk 6 ⟨246527, 250623, 8192, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_464 :
    ltS210b_boxOk 6 ⟨250623, 254719, 8192, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_465 :
    ltS210b_boxOk 6 ⟨254719, 258815, 8192, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_466 :
    ltS210b_boxOk 6 ⟨258815, 262911, 8192, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_467 :
    ltS210b_boxOk 6 ⟨262911, 267007, 8192, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_468 :
    ltS210b_boxOk 6 ⟨267007, 271103, 8192, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_469 :
    ltS210b_boxOk 6 ⟨271103, 275199, 8192, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_470 :
    ltS210b_boxOk 6 ⟨275199, 283391, 8192, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_471 :
    ltS210b_boxOk 6 ⟨283391, 291583, 8192, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_472 :
    ltS210b_boxOk 6 ⟨291583, 299775, 8192, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_473 :
    ltS210b_boxOk 6 ⟨299775, 307967, 8192, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_474 :
    ltS210b_boxOk 6 ⟨307967, 316159, 8192, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_475 :
    ltS210b_boxOk 6 ⟨316159, 324351, 8192, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_476 :
    ltS210b_boxOk 6 ⟨324351, 332543, 8192, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_477 :
    ltS210b_boxOk 6 ⟨332543, 340735, 8192, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_478 :
    ltS210b_boxOk 6 ⟨340735, 348927, 8192, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_479 :
    ltS210b_boxOk 6 ⟨348927, 357119, 8192, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_480 :
    ltS210b_boxOk 6 ⟨357119, 365311, 8192, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_481 :
    ltS210b_boxOk 6 ⟨365311, 373503, 8192, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_482 :
    ltS210b_boxOk 6 ⟨373503, 381695, 8192, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_483 :
    ltS210b_boxOk 6 ⟨381695, 389887, 8192, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_484 :
    ltS210b_boxOk 6 ⟨389887, 398079, 8192, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_485 :
    ltS210b_boxOk 6 ⟨398079, 406271, 8192, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_486 :
    ltS210b_boxOk 6 ⟨406271, 414463, 8192, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_487 :
    ltS210b_boxOk 6 ⟨414463, 422655, 8192, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_488 :
    ltS210b_boxOk 6 ⟨422655, 430847, 8192, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_489 :
    ltS210b_boxOk 6 ⟨430847, 439039, 8192, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_490 :
    ltS210b_boxOk 6 ⟨439039, 447231, 8192, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_491 :
    ltS210b_boxOk 6 ⟨447231, 463615, 8192, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_492 :
    ltS210b_boxOk 6 ⟨927230, 955135, 16384, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_493 :
    ltS210b_boxOk 6 ⟨955135, 983040, 16384, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      59343 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      7 1 (ltS210b_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_59 <|
  hr
private theorem ltS210b_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      71375 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      59343 8192 (ltS210b_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_119 <|
  hr
private theorem ltS210b_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      78223 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      71375 8192 (ltS210b_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_179 <|
  hr
private theorem ltS210b_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      80271 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      78223 8192 (ltS210b_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_239 <|
  hr
private theorem ltS210b_sp6_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      83711 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      80271 8192 (ltS210b_sp6_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_299 <|
  hr
private theorem ltS210b_sp6_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      95743 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      83711 8192 (ltS210b_sp6_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_359 <|
  hr
private theorem ltS210b_sp6_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      135935 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      95743 8192 (ltS210b_sp6_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_419 <|
  hr
private theorem ltS210b_sp6_ok_s7 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      357119 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      135935 8192 (ltS210b_sp6_boxes_c7 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_472 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_473 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_474 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_475 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_476 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_477 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_478 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_479 <|
  hr
private theorem ltS210b_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      357119 8192 ltS210b_sp6_boxes_c8 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_480 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_481 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_482 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_483 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_484 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_485 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_486 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_487 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_488 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_489 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_490 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_491 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_492 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp6_493 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210b_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      6 60 1
      7 1 ltS210b_sp6_boxes = true :=
  ltS210b_sp6_ok_s0 <|
  ltS210b_sp6_ok_s1 <|
  ltS210b_sp6_ok_s2 <|
  ltS210b_sp6_ok_s3 <|
  ltS210b_sp6_ok_s4 <|
  ltS210b_sp6_ok_s5 <|
  ltS210b_sp6_ok_s6 <|
  ltS210b_sp6_ok_s7 <|
  ltS210b_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
