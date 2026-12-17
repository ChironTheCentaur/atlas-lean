/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210aCore

/-!
# Single Spin Chunk 5 for `[0.505940, 0.505980] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS210a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210a_sp12_0 :
    ltS210a_boxOk 12 ⟨13312, 13313, 1024, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_1 :
    ltS210a_boxOk 12 ⟨13313, 13315, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_2 :
    ltS210a_boxOk 12 ⟨13315, 13319, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_3 :
    ltS210a_boxOk 12 ⟨13319, 13323, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_4 :
    ltS210a_boxOk 12 ⟨13323, 13331, 1024, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_5 :
    ltS210a_boxOk 12 ⟨13331, 13339, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_6 :
    ltS210a_boxOk 12 ⟨13339, 13347, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_7 :
    ltS210a_boxOk 12 ⟨13347, 13355, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_8 :
    ltS210a_boxOk 12 ⟨13355, 13363, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_9 :
    ltS210a_boxOk 12 ⟨13363, 13371, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_10 :
    ltS210a_boxOk 12 ⟨13371, 13379, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_11 :
    ltS210a_boxOk 12 ⟨13379, 13387, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_12 :
    ltS210a_boxOk 12 ⟨13387, 13395, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_13 :
    ltS210a_boxOk 12 ⟨13395, 13411, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_14 :
    ltS210a_boxOk 12 ⟨13411, 13427, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_15 :
    ltS210a_boxOk 12 ⟨13427, 13443, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_16 :
    ltS210a_boxOk 12 ⟨13443, 13459, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_17 :
    ltS210a_boxOk 12 ⟨13459, 13475, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_18 :
    ltS210a_boxOk 12 ⟨13475, 13491, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_19 :
    ltS210a_boxOk 12 ⟨13491, 13507, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_20 :
    ltS210a_boxOk 12 ⟨13507, 13523, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_21 :
    ltS210a_boxOk 12 ⟨13523, 13539, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_22 :
    ltS210a_boxOk 12 ⟨13539, 13555, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_23 :
    ltS210a_boxOk 12 ⟨13555, 13571, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_24 :
    ltS210a_boxOk 12 ⟨13571, 13587, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_25 :
    ltS210a_boxOk 12 ⟨13587, 13603, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_26 :
    ltS210a_boxOk 12 ⟨13603, 13619, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_27 :
    ltS210a_boxOk 12 ⟨13619, 13635, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_28 :
    ltS210a_boxOk 12 ⟨13635, 13651, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_29 :
    ltS210a_boxOk 12 ⟨13651, 13667, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_30 :
    ltS210a_boxOk 12 ⟨13667, 13683, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_31 :
    ltS210a_boxOk 12 ⟨13683, 13699, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_32 :
    ltS210a_boxOk 12 ⟨13699, 13715, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_33 :
    ltS210a_boxOk 12 ⟨13715, 13731, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_34 :
    ltS210a_boxOk 12 ⟨13731, 13747, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_35 :
    ltS210a_boxOk 12 ⟨13747, 13763, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_36 :
    ltS210a_boxOk 12 ⟨13763, 13779, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_37 :
    ltS210a_boxOk 12 ⟨13779, 13795, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_38 :
    ltS210a_boxOk 12 ⟨13795, 13811, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_39 :
    ltS210a_boxOk 12 ⟨13811, 13827, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_40 :
    ltS210a_boxOk 12 ⟨13827, 13843, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_41 :
    ltS210a_boxOk 12 ⟨13843, 13859, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_42 :
    ltS210a_boxOk 12 ⟨13859, 13875, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_43 :
    ltS210a_boxOk 12 ⟨13875, 13907, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_44 :
    ltS210a_boxOk 12 ⟨13907, 13939, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_45 :
    ltS210a_boxOk 12 ⟨13939, 13971, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_46 :
    ltS210a_boxOk 12 ⟨13971, 14003, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_47 :
    ltS210a_boxOk 12 ⟨14003, 14035, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_48 :
    ltS210a_boxOk 12 ⟨14035, 14067, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_49 :
    ltS210a_boxOk 12 ⟨14067, 14099, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_50 :
    ltS210a_boxOk 12 ⟨14099, 14131, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_51 :
    ltS210a_boxOk 12 ⟨14131, 14163, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_52 :
    ltS210a_boxOk 12 ⟨14163, 14195, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_53 :
    ltS210a_boxOk 12 ⟨14195, 14227, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_54 :
    ltS210a_boxOk 12 ⟨14227, 14259, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_55 :
    ltS210a_boxOk 12 ⟨14259, 14291, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_56 :
    ltS210a_boxOk 12 ⟨14291, 14323, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_57 :
    ltS210a_boxOk 12 ⟨14323, 14355, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_58 :
    ltS210a_boxOk 12 ⟨14355, 14387, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_59 :
    ltS210a_boxOk 12 ⟨14387, 14419, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_60 :
    ltS210a_boxOk 12 ⟨14419, 14451, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_61 :
    ltS210a_boxOk 12 ⟨14451, 14483, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_62 :
    ltS210a_boxOk 12 ⟨14483, 14515, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_63 :
    ltS210a_boxOk 12 ⟨14515, 14547, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_64 :
    ltS210a_boxOk 12 ⟨14547, 14579, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_65 :
    ltS210a_boxOk 12 ⟨14579, 14611, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_66 :
    ltS210a_boxOk 12 ⟨14611, 14643, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_67 :
    ltS210a_boxOk 12 ⟨14643, 14675, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_68 :
    ltS210a_boxOk 12 ⟨14675, 14707, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_69 :
    ltS210a_boxOk 12 ⟨14707, 14739, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_70 :
    ltS210a_boxOk 12 ⟨14739, 14771, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_71 :
    ltS210a_boxOk 12 ⟨14771, 14803, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_72 :
    ltS210a_boxOk 12 ⟨14803, 14835, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_73 :
    ltS210a_boxOk 12 ⟨14835, 14867, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_74 :
    ltS210a_boxOk 12 ⟨14867, 14899, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_75 :
    ltS210a_boxOk 12 ⟨14899, 14931, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_76 :
    ltS210a_boxOk 12 ⟨14931, 14963, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_77 :
    ltS210a_boxOk 12 ⟨14963, 14995, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_78 :
    ltS210a_boxOk 12 ⟨14995, 15027, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_79 :
    ltS210a_boxOk 12 ⟨15027, 15059, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_80 :
    ltS210a_boxOk 12 ⟨15059, 15091, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_81 :
    ltS210a_boxOk 12 ⟨15091, 15123, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_82 :
    ltS210a_boxOk 12 ⟨15123, 15155, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_83 :
    ltS210a_boxOk 12 ⟨15155, 15187, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_84 :
    ltS210a_boxOk 12 ⟨15187, 15219, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_85 :
    ltS210a_boxOk 12 ⟨15219, 15251, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_86 :
    ltS210a_boxOk 12 ⟨15251, 15283, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_87 :
    ltS210a_boxOk 12 ⟨15283, 15315, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_88 :
    ltS210a_boxOk 12 ⟨15315, 15347, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_89 :
    ltS210a_boxOk 12 ⟨15347, 15379, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_90 :
    ltS210a_boxOk 12 ⟨15379, 15411, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_91 :
    ltS210a_boxOk 12 ⟨15411, 15443, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_92 :
    ltS210a_boxOk 12 ⟨15443, 15475, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_93 :
    ltS210a_boxOk 12 ⟨15475, 15507, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_94 :
    ltS210a_boxOk 12 ⟨15507, 15571, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_95 :
    ltS210a_boxOk 12 ⟨15571, 15635, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_96 :
    ltS210a_boxOk 12 ⟨15635, 15699, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_97 :
    ltS210a_boxOk 12 ⟨15699, 15763, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_98 :
    ltS210a_boxOk 12 ⟨15763, 15827, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_99 :
    ltS210a_boxOk 12 ⟨15827, 15891, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_100 :
    ltS210a_boxOk 12 ⟨15891, 15955, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_101 :
    ltS210a_boxOk 12 ⟨15955, 16019, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_102 :
    ltS210a_boxOk 12 ⟨16019, 16083, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_103 :
    ltS210a_boxOk 12 ⟨16083, 16147, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_104 :
    ltS210a_boxOk 12 ⟨16147, 16211, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_105 :
    ltS210a_boxOk 12 ⟨16211, 16275, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_106 :
    ltS210a_boxOk 12 ⟨16275, 16339, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_107 :
    ltS210a_boxOk 12 ⟨16339, 16403, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_108 :
    ltS210a_boxOk 12 ⟨16403, 16467, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_109 :
    ltS210a_boxOk 12 ⟨16467, 16531, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_110 :
    ltS210a_boxOk 12 ⟨16531, 16595, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_111 :
    ltS210a_boxOk 12 ⟨16595, 16659, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_112 :
    ltS210a_boxOk 12 ⟨16659, 16723, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_113 :
    ltS210a_boxOk 12 ⟨16723, 16787, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_114 :
    ltS210a_boxOk 12 ⟨16787, 16851, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_115 :
    ltS210a_boxOk 12 ⟨16851, 16915, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_116 :
    ltS210a_boxOk 12 ⟨16915, 16979, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_117 :
    ltS210a_boxOk 12 ⟨16979, 17043, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_118 :
    ltS210a_boxOk 12 ⟨17043, 17107, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_119 :
    ltS210a_boxOk 12 ⟨17107, 17171, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_120 :
    ltS210a_boxOk 12 ⟨17171, 17235, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_121 :
    ltS210a_boxOk 12 ⟨17235, 17299, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_122 :
    ltS210a_boxOk 12 ⟨17299, 17363, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_123 :
    ltS210a_boxOk 12 ⟨17363, 17427, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_124 :
    ltS210a_boxOk 12 ⟨17427, 17491, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_125 :
    ltS210a_boxOk 12 ⟨17491, 17555, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_126 :
    ltS210a_boxOk 12 ⟨17555, 17619, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_127 :
    ltS210a_boxOk 12 ⟨17619, 17683, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_128 :
    ltS210a_boxOk 12 ⟨17683, 17811, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_129 :
    ltS210a_boxOk 12 ⟨17811, 17939, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_130 :
    ltS210a_boxOk 12 ⟨17939, 18067, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_131 :
    ltS210a_boxOk 12 ⟨18067, 18195, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_132 :
    ltS210a_boxOk 12 ⟨18195, 18323, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_133 :
    ltS210a_boxOk 12 ⟨18323, 18451, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_134 :
    ltS210a_boxOk 12 ⟨18451, 18579, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_135 :
    ltS210a_boxOk 12 ⟨18579, 18707, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_136 :
    ltS210a_boxOk 12 ⟨18707, 18835, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_137 :
    ltS210a_boxOk 12 ⟨18835, 18963, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_138 :
    ltS210a_boxOk 12 ⟨18963, 19091, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_139 :
    ltS210a_boxOk 12 ⟨19091, 19219, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_140 :
    ltS210a_boxOk 12 ⟨19219, 19347, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_141 :
    ltS210a_boxOk 12 ⟨19347, 19475, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_142 :
    ltS210a_boxOk 12 ⟨19475, 19603, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_143 :
    ltS210a_boxOk 12 ⟨19603, 19731, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_144 :
    ltS210a_boxOk 12 ⟨19731, 19859, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_145 :
    ltS210a_boxOk 12 ⟨19859, 19987, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_146 :
    ltS210a_boxOk 12 ⟨19987, 20115, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_147 :
    ltS210a_boxOk 12 ⟨20115, 20243, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_148 :
    ltS210a_boxOk 12 ⟨20243, 20371, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_149 :
    ltS210a_boxOk 12 ⟨20371, 20499, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_150 :
    ltS210a_boxOk 12 ⟨20499, 20627, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_151 :
    ltS210a_boxOk 12 ⟨20627, 20755, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_152 :
    ltS210a_boxOk 12 ⟨20755, 20883, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_153 :
    ltS210a_boxOk 12 ⟨20883, 21011, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_154 :
    ltS210a_boxOk 12 ⟨21011, 21139, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_155 :
    ltS210a_boxOk 12 ⟨21139, 21267, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_156 :
    ltS210a_boxOk 12 ⟨21267, 21523, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_157 :
    ltS210a_boxOk 12 ⟨21523, 21779, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_158 :
    ltS210a_boxOk 12 ⟨21779, 22035, 1024, 20, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_159 :
    ltS210a_boxOk 12 ⟨22035, 22291, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_160 :
    ltS210a_boxOk 12 ⟨22291, 22547, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_161 :
    ltS210a_boxOk 12 ⟨22547, 22803, 1024, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_162 :
    ltS210a_boxOk 12 ⟨22803, 23059, 1024, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_163 :
    ltS210a_boxOk 12 ⟨23059, 23315, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_164 :
    ltS210a_boxOk 12 ⟨23315, 23571, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_165 :
    ltS210a_boxOk 12 ⟨23571, 23827, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_166 :
    ltS210a_boxOk 12 ⟨23827, 24083, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_167 :
    ltS210a_boxOk 12 ⟨24083, 24339, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_168 :
    ltS210a_boxOk 12 ⟨24339, 24595, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_169 :
    ltS210a_boxOk 12 ⟨24595, 24851, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_170 :
    ltS210a_boxOk 12 ⟨24851, 25107, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_171 :
    ltS210a_boxOk 12 ⟨25107, 25363, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_172 :
    ltS210a_boxOk 12 ⟨25363, 25619, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_173 :
    ltS210a_boxOk 12 ⟨25619, 25875, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_174 :
    ltS210a_boxOk 12 ⟨25875, 26131, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_175 :
    ltS210a_boxOk 12 ⟨26131, 26387, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_176 :
    ltS210a_boxOk 12 ⟨26387, 26643, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_177 :
    ltS210a_boxOk 12 ⟨26643, 26899, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_178 :
    ltS210a_boxOk 12 ⟨26899, 27155, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_179 :
    ltS210a_boxOk 12 ⟨27155, 27667, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_180 :
    ltS210a_boxOk 12 ⟨27667, 28179, 1024, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_181 :
    ltS210a_boxOk 12 ⟨28179, 28691, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_182 :
    ltS210a_boxOk 12 ⟨28691, 29203, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_183 :
    ltS210a_boxOk 12 ⟨29203, 29715, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_184 :
    ltS210a_boxOk 12 ⟨29715, 30227, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_185 :
    ltS210a_boxOk 12 ⟨30227, 30739, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_186 :
    ltS210a_boxOk 12 ⟨30739, 31251, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_187 :
    ltS210a_boxOk 12 ⟨31251, 31763, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_188 :
    ltS210a_boxOk 12 ⟨31763, 32275, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_189 :
    ltS210a_boxOk 12 ⟨32275, 32787, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_190 :
    ltS210a_boxOk 12 ⟨32787, 33299, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_191 :
    ltS210a_boxOk 12 ⟨33299, 33811, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_192 :
    ltS210a_boxOk 12 ⟨33811, 34323, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_193 :
    ltS210a_boxOk 12 ⟨34323, 34835, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_194 :
    ltS210a_boxOk 12 ⟨34835, 35347, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_195 :
    ltS210a_boxOk 12 ⟨35347, 35859, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_196 :
    ltS210a_boxOk 12 ⟨35859, 36371, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_197 :
    ltS210a_boxOk 12 ⟨36371, 36883, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_198 :
    ltS210a_boxOk 12 ⟨36883, 37395, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_199 :
    ltS210a_boxOk 12 ⟨37395, 37907, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_200 :
    ltS210a_boxOk 12 ⟨37907, 38931, 1024, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_201 :
    ltS210a_boxOk 12 ⟨38931, 39955, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_202 :
    ltS210a_boxOk 12 ⟨39955, 40979, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_203 :
    ltS210a_boxOk 12 ⟨40979, 42003, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_204 :
    ltS210a_boxOk 12 ⟨42003, 43027, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_205 :
    ltS210a_boxOk 12 ⟨43027, 44051, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_206 :
    ltS210a_boxOk 12 ⟨44051, 45075, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_207 :
    ltS210a_boxOk 12 ⟨45075, 46099, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_208 :
    ltS210a_boxOk 12 ⟨46099, 47123, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_209 :
    ltS210a_boxOk 12 ⟨47123, 48147, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_210 :
    ltS210a_boxOk 12 ⟨48147, 49171, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_211 :
    ltS210a_boxOk 12 ⟨49171, 50195, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_212 :
    ltS210a_boxOk 12 ⟨50195, 51219, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_213 :
    ltS210a_boxOk 12 ⟨51219, 52243, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_214 :
    ltS210a_boxOk 12 ⟨52243, 53267, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_215 :
    ltS210a_boxOk 12 ⟨53267, 54291, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_216 :
    ltS210a_boxOk 12 ⟨54291, 55315, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_217 :
    ltS210a_boxOk 12 ⟨55315, 56339, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_218 :
    ltS210a_boxOk 12 ⟨56339, 57363, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_219 :
    ltS210a_boxOk 12 ⟨57363, 58387, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_220 :
    ltS210a_boxOk 12 ⟨58387, 60435, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_221 :
    ltS210a_boxOk 12 ⟨60435, 61440, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      12 60 1
      14419 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      12 60 1
      13 1 (ltS210a_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_59 <|
  hr
private theorem ltS210a_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      12 60 1
      17171 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      12 60 1
      14419 1024 (ltS210a_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_119 <|
  hr
private theorem ltS210a_sp12_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      12 60 1
      27667 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      12 60 1
      17171 1024 (ltS210a_sp12_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_179 <|
  hr
private theorem ltS210a_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      12 60 1
      27667 1024 ltS210a_sp12_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp12_221 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210a_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      12 60 1
      13 1 ltS210a_sp12_boxes = true :=
  ltS210a_sp12_ok_s0 <|
  ltS210a_sp12_ok_s1 <|
  ltS210a_sp12_ok_s2 <|
  ltS210a_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
