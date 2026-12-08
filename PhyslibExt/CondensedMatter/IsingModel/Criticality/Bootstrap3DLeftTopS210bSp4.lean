/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210bCore

/-!
# Single Spin Chunk 4 for `[0.505980, 0.506000] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS210b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210b_sp10_0 :
    ltS210b_boxOk 10 ⟨5632, 5633, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_1 :
    ltS210b_boxOk 10 ⟨5633, 5634, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_2 :
    ltS210b_boxOk 10 ⟨5634, 5635, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_3 :
    ltS210b_boxOk 10 ⟨5635, 5636, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_4 :
    ltS210b_boxOk 10 ⟨5636, 5637, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_5 :
    ltS210b_boxOk 10 ⟨5637, 5638, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_6 :
    ltS210b_boxOk 10 ⟨5638, 5639, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_7 :
    ltS210b_boxOk 10 ⟨5639, 5640, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_8 :
    ltS210b_boxOk 10 ⟨5640, 5641, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_9 :
    ltS210b_boxOk 10 ⟨11282, 11283, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_10 :
    ltS210b_boxOk 10 ⟨11283, 11284, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_11 :
    ltS210b_boxOk 10 ⟨11284, 11285, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_12 :
    ltS210b_boxOk 10 ⟨11285, 11286, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_13 :
    ltS210b_boxOk 10 ⟨11286, 11287, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_14 :
    ltS210b_boxOk 10 ⟨11287, 11288, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_15 :
    ltS210b_boxOk 10 ⟨11288, 11289, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_16 :
    ltS210b_boxOk 10 ⟨11289, 11290, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_17 :
    ltS210b_boxOk 10 ⟨11290, 11291, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_18 :
    ltS210b_boxOk 10 ⟨11291, 11292, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_19 :
    ltS210b_boxOk 10 ⟨22584, 22585, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_20 :
    ltS210b_boxOk 10 ⟨22585, 22586, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_21 :
    ltS210b_boxOk 10 ⟨22586, 22587, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_22 :
    ltS210b_boxOk 10 ⟨22587, 22588, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_23 :
    ltS210b_boxOk 10 ⟨22588, 22589, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_24 :
    ltS210b_boxOk 10 ⟨22589, 22590, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_25 :
    ltS210b_boxOk 10 ⟨22590, 22591, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_26 :
    ltS210b_boxOk 10 ⟨22591, 22593, 2048, 25, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_27 :
    ltS210b_boxOk 10 ⟨22593, 22595, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_28 :
    ltS210b_boxOk 10 ⟨22595, 22597, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_29 :
    ltS210b_boxOk 10 ⟨22597, 22599, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_30 :
    ltS210b_boxOk 10 ⟨22599, 22601, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_31 :
    ltS210b_boxOk 10 ⟨22601, 22603, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_32 :
    ltS210b_boxOk 10 ⟨22603, 22605, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_33 :
    ltS210b_boxOk 10 ⟨22605, 22607, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_34 :
    ltS210b_boxOk 10 ⟨22607, 22609, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_35 :
    ltS210b_boxOk 10 ⟨22609, 22611, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_36 :
    ltS210b_boxOk 10 ⟨22611, 22615, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_37 :
    ltS210b_boxOk 10 ⟨22615, 22619, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_38 :
    ltS210b_boxOk 10 ⟨22619, 22623, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_39 :
    ltS210b_boxOk 10 ⟨22623, 22627, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_40 :
    ltS210b_boxOk 10 ⟨22627, 22631, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_41 :
    ltS210b_boxOk 10 ⟨22631, 22635, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_42 :
    ltS210b_boxOk 10 ⟨22635, 22639, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_43 :
    ltS210b_boxOk 10 ⟨22639, 22643, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_44 :
    ltS210b_boxOk 10 ⟨22643, 22647, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_45 :
    ltS210b_boxOk 10 ⟨22647, 22651, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_46 :
    ltS210b_boxOk 10 ⟨22651, 22655, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_47 :
    ltS210b_boxOk 10 ⟨22655, 22659, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_48 :
    ltS210b_boxOk 10 ⟨22659, 22667, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_49 :
    ltS210b_boxOk 10 ⟨22667, 22675, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_50 :
    ltS210b_boxOk 10 ⟨22675, 22683, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_51 :
    ltS210b_boxOk 10 ⟨22683, 22691, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_52 :
    ltS210b_boxOk 10 ⟨22691, 22699, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_53 :
    ltS210b_boxOk 10 ⟨22699, 22707, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_54 :
    ltS210b_boxOk 10 ⟨22707, 22715, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_55 :
    ltS210b_boxOk 10 ⟨22715, 22723, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_56 :
    ltS210b_boxOk 10 ⟨22723, 22731, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_57 :
    ltS210b_boxOk 10 ⟨22731, 22739, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_58 :
    ltS210b_boxOk 10 ⟨22739, 22747, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_59 :
    ltS210b_boxOk 10 ⟨22747, 22755, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_60 :
    ltS210b_boxOk 10 ⟨22755, 22763, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_61 :
    ltS210b_boxOk 10 ⟨22763, 22771, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_62 :
    ltS210b_boxOk 10 ⟨22771, 22779, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_63 :
    ltS210b_boxOk 10 ⟨22779, 22787, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_64 :
    ltS210b_boxOk 10 ⟨22787, 22795, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_65 :
    ltS210b_boxOk 10 ⟨22795, 22811, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_66 :
    ltS210b_boxOk 10 ⟨22811, 22827, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_67 :
    ltS210b_boxOk 10 ⟨22827, 22843, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_68 :
    ltS210b_boxOk 10 ⟨22843, 22859, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_69 :
    ltS210b_boxOk 10 ⟨22859, 22875, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_70 :
    ltS210b_boxOk 10 ⟨22875, 22891, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_71 :
    ltS210b_boxOk 10 ⟨22891, 22907, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_72 :
    ltS210b_boxOk 10 ⟨22907, 22923, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_73 :
    ltS210b_boxOk 10 ⟨22923, 22939, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_74 :
    ltS210b_boxOk 10 ⟨22939, 22955, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_75 :
    ltS210b_boxOk 10 ⟨22955, 22971, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_76 :
    ltS210b_boxOk 10 ⟨22971, 22987, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_77 :
    ltS210b_boxOk 10 ⟨22987, 23003, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_78 :
    ltS210b_boxOk 10 ⟨23003, 23019, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_79 :
    ltS210b_boxOk 10 ⟨23019, 23035, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_80 :
    ltS210b_boxOk 10 ⟨23035, 23051, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_81 :
    ltS210b_boxOk 10 ⟨23051, 23067, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_82 :
    ltS210b_boxOk 10 ⟨23067, 23083, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_83 :
    ltS210b_boxOk 10 ⟨23083, 23099, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_84 :
    ltS210b_boxOk 10 ⟨23099, 23115, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_85 :
    ltS210b_boxOk 10 ⟨23115, 23131, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_86 :
    ltS210b_boxOk 10 ⟨23131, 23147, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_87 :
    ltS210b_boxOk 10 ⟨23147, 23163, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_88 :
    ltS210b_boxOk 10 ⟨23163, 23179, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_89 :
    ltS210b_boxOk 10 ⟨23179, 23195, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_90 :
    ltS210b_boxOk 10 ⟨23195, 23211, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_91 :
    ltS210b_boxOk 10 ⟨23211, 23227, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_92 :
    ltS210b_boxOk 10 ⟨23227, 23243, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_93 :
    ltS210b_boxOk 10 ⟨23243, 23259, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_94 :
    ltS210b_boxOk 10 ⟨23259, 23275, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_95 :
    ltS210b_boxOk 10 ⟨23275, 23291, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_96 :
    ltS210b_boxOk 10 ⟨23291, 23307, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_97 :
    ltS210b_boxOk 10 ⟨23307, 23339, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_98 :
    ltS210b_boxOk 10 ⟨23339, 23371, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_99 :
    ltS210b_boxOk 10 ⟨23371, 23403, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_100 :
    ltS210b_boxOk 10 ⟨23403, 23435, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_101 :
    ltS210b_boxOk 10 ⟨23435, 23467, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_102 :
    ltS210b_boxOk 10 ⟨23467, 23499, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_103 :
    ltS210b_boxOk 10 ⟨23499, 23531, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_104 :
    ltS210b_boxOk 10 ⟨23531, 23563, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_105 :
    ltS210b_boxOk 10 ⟨23563, 23595, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_106 :
    ltS210b_boxOk 10 ⟨23595, 23627, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_107 :
    ltS210b_boxOk 10 ⟨23627, 23659, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_108 :
    ltS210b_boxOk 10 ⟨23659, 23691, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_109 :
    ltS210b_boxOk 10 ⟨23691, 23723, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_110 :
    ltS210b_boxOk 10 ⟨23723, 23755, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_111 :
    ltS210b_boxOk 10 ⟨23755, 23787, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_112 :
    ltS210b_boxOk 10 ⟨23787, 23819, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_113 :
    ltS210b_boxOk 10 ⟨23819, 23851, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_114 :
    ltS210b_boxOk 10 ⟨23851, 23883, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_115 :
    ltS210b_boxOk 10 ⟨23883, 23915, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_116 :
    ltS210b_boxOk 10 ⟨23915, 23947, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_117 :
    ltS210b_boxOk 10 ⟨23947, 23979, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_118 :
    ltS210b_boxOk 10 ⟨23979, 24011, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_119 :
    ltS210b_boxOk 10 ⟨24011, 24043, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_120 :
    ltS210b_boxOk 10 ⟨24043, 24075, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_121 :
    ltS210b_boxOk 10 ⟨24075, 24107, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_122 :
    ltS210b_boxOk 10 ⟨24107, 24139, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_123 :
    ltS210b_boxOk 10 ⟨24139, 24171, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_124 :
    ltS210b_boxOk 10 ⟨24171, 24203, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_125 :
    ltS210b_boxOk 10 ⟨24203, 24235, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_126 :
    ltS210b_boxOk 10 ⟨24235, 24267, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_127 :
    ltS210b_boxOk 10 ⟨24267, 24299, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_128 :
    ltS210b_boxOk 10 ⟨24299, 24331, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_129 :
    ltS210b_boxOk 10 ⟨24331, 24363, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_130 :
    ltS210b_boxOk 10 ⟨24363, 24395, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_131 :
    ltS210b_boxOk 10 ⟨24395, 24427, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_132 :
    ltS210b_boxOk 10 ⟨24427, 24459, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_133 :
    ltS210b_boxOk 10 ⟨24459, 24491, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_134 :
    ltS210b_boxOk 10 ⟨24491, 24523, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_135 :
    ltS210b_boxOk 10 ⟨24523, 24555, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_136 :
    ltS210b_boxOk 10 ⟨24555, 24587, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_137 :
    ltS210b_boxOk 10 ⟨24587, 24619, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_138 :
    ltS210b_boxOk 10 ⟨24619, 24651, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_139 :
    ltS210b_boxOk 10 ⟨24651, 24683, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_140 :
    ltS210b_boxOk 10 ⟨24683, 24715, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_141 :
    ltS210b_boxOk 10 ⟨24715, 24747, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_142 :
    ltS210b_boxOk 10 ⟨24747, 24779, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_143 :
    ltS210b_boxOk 10 ⟨24779, 24811, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_144 :
    ltS210b_boxOk 10 ⟨24811, 24843, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_145 :
    ltS210b_boxOk 10 ⟨24843, 24875, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_146 :
    ltS210b_boxOk 10 ⟨24875, 24907, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_147 :
    ltS210b_boxOk 10 ⟨24907, 24939, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_148 :
    ltS210b_boxOk 10 ⟨24939, 24971, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_149 :
    ltS210b_boxOk 10 ⟨24971, 25003, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_150 :
    ltS210b_boxOk 10 ⟨25003, 25035, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_151 :
    ltS210b_boxOk 10 ⟨25035, 25067, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_152 :
    ltS210b_boxOk 10 ⟨25067, 25099, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_153 :
    ltS210b_boxOk 10 ⟨25099, 25131, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_154 :
    ltS210b_boxOk 10 ⟨25131, 25163, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_155 :
    ltS210b_boxOk 10 ⟨25163, 25195, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_156 :
    ltS210b_boxOk 10 ⟨25195, 25227, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_157 :
    ltS210b_boxOk 10 ⟨25227, 25259, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_158 :
    ltS210b_boxOk 10 ⟨25259, 25291, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_159 :
    ltS210b_boxOk 10 ⟨25291, 25323, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_160 :
    ltS210b_boxOk 10 ⟨25323, 25355, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_161 :
    ltS210b_boxOk 10 ⟨25355, 25387, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_162 :
    ltS210b_boxOk 10 ⟨25387, 25419, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_163 :
    ltS210b_boxOk 10 ⟨25419, 25451, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_164 :
    ltS210b_boxOk 10 ⟨25451, 25483, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_165 :
    ltS210b_boxOk 10 ⟨25483, 25515, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_166 :
    ltS210b_boxOk 10 ⟨25515, 25547, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_167 :
    ltS210b_boxOk 10 ⟨25547, 25579, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_168 :
    ltS210b_boxOk 10 ⟨25579, 25611, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_169 :
    ltS210b_boxOk 10 ⟨25611, 25643, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_170 :
    ltS210b_boxOk 10 ⟨25643, 25675, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_171 :
    ltS210b_boxOk 10 ⟨25675, 25707, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_172 :
    ltS210b_boxOk 10 ⟨25707, 25739, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_173 :
    ltS210b_boxOk 10 ⟨25739, 25771, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_174 :
    ltS210b_boxOk 10 ⟨25771, 25803, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_175 :
    ltS210b_boxOk 10 ⟨25803, 25835, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_176 :
    ltS210b_boxOk 10 ⟨25835, 25867, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_177 :
    ltS210b_boxOk 10 ⟨25867, 25899, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_178 :
    ltS210b_boxOk 10 ⟨25899, 25931, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_179 :
    ltS210b_boxOk 10 ⟨25931, 25963, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_180 :
    ltS210b_boxOk 10 ⟨25963, 26027, 2048, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_181 :
    ltS210b_boxOk 10 ⟨26027, 26091, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_182 :
    ltS210b_boxOk 10 ⟨26091, 26155, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_183 :
    ltS210b_boxOk 10 ⟨26155, 26219, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_184 :
    ltS210b_boxOk 10 ⟨26219, 26283, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_185 :
    ltS210b_boxOk 10 ⟨26283, 26347, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_186 :
    ltS210b_boxOk 10 ⟨26347, 26411, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_187 :
    ltS210b_boxOk 10 ⟨26411, 26475, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_188 :
    ltS210b_boxOk 10 ⟨26475, 26539, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_189 :
    ltS210b_boxOk 10 ⟨26539, 26603, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_190 :
    ltS210b_boxOk 10 ⟨26603, 26667, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_191 :
    ltS210b_boxOk 10 ⟨26667, 26731, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_192 :
    ltS210b_boxOk 10 ⟨26731, 26795, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_193 :
    ltS210b_boxOk 10 ⟨26795, 26859, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_194 :
    ltS210b_boxOk 10 ⟨26859, 26923, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_195 :
    ltS210b_boxOk 10 ⟨26923, 26987, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_196 :
    ltS210b_boxOk 10 ⟨26987, 27051, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_197 :
    ltS210b_boxOk 10 ⟨27051, 27115, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_198 :
    ltS210b_boxOk 10 ⟨27115, 27179, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_199 :
    ltS210b_boxOk 10 ⟨27179, 27243, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_200 :
    ltS210b_boxOk 10 ⟨27243, 27307, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_201 :
    ltS210b_boxOk 10 ⟨27307, 27371, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_202 :
    ltS210b_boxOk 10 ⟨27371, 27435, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_203 :
    ltS210b_boxOk 10 ⟨27435, 27499, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_204 :
    ltS210b_boxOk 10 ⟨27499, 27563, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_205 :
    ltS210b_boxOk 10 ⟨27563, 27627, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_206 :
    ltS210b_boxOk 10 ⟨27627, 27691, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_207 :
    ltS210b_boxOk 10 ⟨27691, 27755, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_208 :
    ltS210b_boxOk 10 ⟨27755, 27819, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_209 :
    ltS210b_boxOk 10 ⟨27819, 27883, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_210 :
    ltS210b_boxOk 10 ⟨27883, 27947, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_211 :
    ltS210b_boxOk 10 ⟨27947, 28011, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_212 :
    ltS210b_boxOk 10 ⟨28011, 28075, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_213 :
    ltS210b_boxOk 10 ⟨28075, 28139, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_214 :
    ltS210b_boxOk 10 ⟨28139, 28203, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_215 :
    ltS210b_boxOk 10 ⟨28203, 28267, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_216 :
    ltS210b_boxOk 10 ⟨28267, 28331, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_217 :
    ltS210b_boxOk 10 ⟨28331, 28395, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_218 :
    ltS210b_boxOk 10 ⟨28395, 28459, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_219 :
    ltS210b_boxOk 10 ⟨28459, 28587, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_220 :
    ltS210b_boxOk 10 ⟨28587, 28715, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_221 :
    ltS210b_boxOk 10 ⟨28715, 28843, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_222 :
    ltS210b_boxOk 10 ⟨28843, 28971, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_223 :
    ltS210b_boxOk 10 ⟨28971, 29099, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_224 :
    ltS210b_boxOk 10 ⟨29099, 29227, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_225 :
    ltS210b_boxOk 10 ⟨29227, 29355, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_226 :
    ltS210b_boxOk 10 ⟨29355, 29483, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_227 :
    ltS210b_boxOk 10 ⟨29483, 29611, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_228 :
    ltS210b_boxOk 10 ⟨29611, 29739, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_229 :
    ltS210b_boxOk 10 ⟨29739, 29867, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_230 :
    ltS210b_boxOk 10 ⟨29867, 29995, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_231 :
    ltS210b_boxOk 10 ⟨29995, 30123, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_232 :
    ltS210b_boxOk 10 ⟨30123, 30251, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_233 :
    ltS210b_boxOk 10 ⟨30251, 30379, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_234 :
    ltS210b_boxOk 10 ⟨30379, 30507, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_235 :
    ltS210b_boxOk 10 ⟨30507, 30635, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_236 :
    ltS210b_boxOk 10 ⟨30635, 30763, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_237 :
    ltS210b_boxOk 10 ⟨30763, 30891, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_238 :
    ltS210b_boxOk 10 ⟨30891, 31019, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_239 :
    ltS210b_boxOk 10 ⟨31019, 31147, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_240 :
    ltS210b_boxOk 10 ⟨31147, 31275, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_241 :
    ltS210b_boxOk 10 ⟨31275, 31403, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_242 :
    ltS210b_boxOk 10 ⟨31403, 31531, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_243 :
    ltS210b_boxOk 10 ⟨31531, 31659, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_244 :
    ltS210b_boxOk 10 ⟨31659, 31787, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_245 :
    ltS210b_boxOk 10 ⟨31787, 31915, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_246 :
    ltS210b_boxOk 10 ⟨31915, 32043, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_247 :
    ltS210b_boxOk 10 ⟨32043, 32171, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_248 :
    ltS210b_boxOk 10 ⟨32171, 32299, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_249 :
    ltS210b_boxOk 10 ⟨32299, 32427, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_250 :
    ltS210b_boxOk 10 ⟨32427, 32555, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_251 :
    ltS210b_boxOk 10 ⟨32555, 32811, 2048, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_252 :
    ltS210b_boxOk 10 ⟨32811, 33067, 2048, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_253 :
    ltS210b_boxOk 10 ⟨33067, 33323, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_254 :
    ltS210b_boxOk 10 ⟨33323, 33579, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_255 :
    ltS210b_boxOk 10 ⟨33579, 33835, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_256 :
    ltS210b_boxOk 10 ⟨33835, 34091, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_257 :
    ltS210b_boxOk 10 ⟨34091, 34347, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_258 :
    ltS210b_boxOk 10 ⟨34347, 34603, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_259 :
    ltS210b_boxOk 10 ⟨34603, 34859, 2048, 22, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_260 :
    ltS210b_boxOk 10 ⟨34859, 35115, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_261 :
    ltS210b_boxOk 10 ⟨35115, 35371, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_262 :
    ltS210b_boxOk 10 ⟨35371, 35627, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_263 :
    ltS210b_boxOk 10 ⟨35627, 35883, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_264 :
    ltS210b_boxOk 10 ⟨35883, 36139, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_265 :
    ltS210b_boxOk 10 ⟨36139, 36395, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_266 :
    ltS210b_boxOk 10 ⟨36395, 36651, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_267 :
    ltS210b_boxOk 10 ⟨36651, 36907, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_268 :
    ltS210b_boxOk 10 ⟨36907, 37163, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_269 :
    ltS210b_boxOk 10 ⟨37163, 37419, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_270 :
    ltS210b_boxOk 10 ⟨37419, 37675, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_271 :
    ltS210b_boxOk 10 ⟨37675, 37931, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_272 :
    ltS210b_boxOk 10 ⟨37931, 38187, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_273 :
    ltS210b_boxOk 10 ⟨38187, 38443, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_274 :
    ltS210b_boxOk 10 ⟨38443, 38699, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_275 :
    ltS210b_boxOk 10 ⟨38699, 38955, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_276 :
    ltS210b_boxOk 10 ⟨38955, 39211, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_277 :
    ltS210b_boxOk 10 ⟨39211, 39467, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_278 :
    ltS210b_boxOk 10 ⟨39467, 39723, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_279 :
    ltS210b_boxOk 10 ⟨39723, 40235, 2048, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_280 :
    ltS210b_boxOk 10 ⟨40235, 40747, 2048, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_281 :
    ltS210b_boxOk 10 ⟨40747, 41259, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_282 :
    ltS210b_boxOk 10 ⟨41259, 41771, 2048, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_283 :
    ltS210b_boxOk 10 ⟨41771, 42283, 2048, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_284 :
    ltS210b_boxOk 10 ⟨42283, 42795, 2048, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_285 :
    ltS210b_boxOk 10 ⟨42795, 43307, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_286 :
    ltS210b_boxOk 10 ⟨43307, 43819, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_287 :
    ltS210b_boxOk 10 ⟨43819, 44331, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_288 :
    ltS210b_boxOk 10 ⟨44331, 44843, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_289 :
    ltS210b_boxOk 10 ⟨44843, 45355, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_290 :
    ltS210b_boxOk 10 ⟨45355, 45867, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_291 :
    ltS210b_boxOk 10 ⟨45867, 46379, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_292 :
    ltS210b_boxOk 10 ⟨46379, 46891, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_293 :
    ltS210b_boxOk 10 ⟨46891, 47403, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_294 :
    ltS210b_boxOk 10 ⟨47403, 47915, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_295 :
    ltS210b_boxOk 10 ⟨47915, 48427, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_296 :
    ltS210b_boxOk 10 ⟨48427, 48939, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_297 :
    ltS210b_boxOk 10 ⟨48939, 49451, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_298 :
    ltS210b_boxOk 10 ⟨49451, 49963, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_299 :
    ltS210b_boxOk 10 ⟨49963, 50475, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_300 :
    ltS210b_boxOk 10 ⟨50475, 50987, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_301 :
    ltS210b_boxOk 10 ⟨50987, 51499, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_302 :
    ltS210b_boxOk 10 ⟨51499, 52011, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_303 :
    ltS210b_boxOk 10 ⟨52011, 53035, 2048, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_304 :
    ltS210b_boxOk 10 ⟨53035, 54059, 2048, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_305 :
    ltS210b_boxOk 10 ⟨54059, 55083, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_306 :
    ltS210b_boxOk 10 ⟨55083, 56107, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_307 :
    ltS210b_boxOk 10 ⟨56107, 57131, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_308 :
    ltS210b_boxOk 10 ⟨57131, 58155, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_309 :
    ltS210b_boxOk 10 ⟨58155, 59179, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_310 :
    ltS210b_boxOk 10 ⟨59179, 60203, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_311 :
    ltS210b_boxOk 10 ⟨60203, 61227, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_312 :
    ltS210b_boxOk 10 ⟨61227, 62251, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_313 :
    ltS210b_boxOk 10 ⟨62251, 63275, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_314 :
    ltS210b_boxOk 10 ⟨63275, 64299, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_315 :
    ltS210b_boxOk 10 ⟨64299, 65323, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_316 :
    ltS210b_boxOk 10 ⟨65323, 66347, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_317 :
    ltS210b_boxOk 10 ⟨66347, 67371, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_318 :
    ltS210b_boxOk 10 ⟨67371, 68395, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_319 :
    ltS210b_boxOk 10 ⟨68395, 69419, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_320 :
    ltS210b_boxOk 10 ⟨69419, 70443, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_321 :
    ltS210b_boxOk 10 ⟨70443, 71467, 2048, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_322 :
    ltS210b_boxOk 10 ⟨71467, 72491, 2048, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_323 :
    ltS210b_boxOk 10 ⟨72491, 73515, 2048, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_324 :
    ltS210b_boxOk 10 ⟨73515, 75563, 2048, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_325 :
    ltS210b_boxOk 10 ⟨75563, 77611, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_326 :
    ltS210b_boxOk 10 ⟨77611, 79659, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_327 :
    ltS210b_boxOk 10 ⟨79659, 81707, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_328 :
    ltS210b_boxOk 10 ⟨81707, 83755, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_329 :
    ltS210b_boxOk 10 ⟨83755, 85803, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_330 :
    ltS210b_boxOk 10 ⟨85803, 87851, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_331 :
    ltS210b_boxOk 10 ⟨87851, 89899, 2048, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_332 :
    ltS210b_boxOk 10 ⟨89899, 91947, 2048, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_333 :
    ltS210b_boxOk 10 ⟨91947, 93995, 2048, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_334 :
    ltS210b_boxOk 10 ⟨93995, 96043, 2048, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_335 :
    ltS210b_boxOk 10 ⟨96043, 98091, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_336 :
    ltS210b_boxOk 10 ⟨98091, 100139, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_337 :
    ltS210b_boxOk 10 ⟨100139, 102187, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_338 :
    ltS210b_boxOk 10 ⟨102187, 104235, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_339 :
    ltS210b_boxOk 10 ⟨104235, 106283, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_340 :
    ltS210b_boxOk 10 ⟨106283, 108331, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_341 :
    ltS210b_boxOk 10 ⟨108331, 110379, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_342 :
    ltS210b_boxOk 10 ⟨110379, 112427, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_343 :
    ltS210b_boxOk 10 ⟨112427, 114475, 2048, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_344 :
    ltS210b_boxOk 10 ⟨114475, 118571, 2048, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_345 :
    ltS210b_boxOk 10 ⟨118571, 122880, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      10 60 1
      22755 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      10 60 1
      11 1 (ltS210b_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_59 <|
  hr
private theorem ltS210b_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      10 60 1
      24043 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      10 60 1
      22755 2048 (ltS210b_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_119 <|
  hr
private theorem ltS210b_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      10 60 1
      25963 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      10 60 1
      24043 2048 (ltS210b_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_179 <|
  hr
private theorem ltS210b_sp10_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      10 60 1
      31147 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      10 60 1
      25963 2048 (ltS210b_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_239 <|
  hr
private theorem ltS210b_sp10_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      10 60 1
      50475 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      10 60 1
      31147 2048 (ltS210b_sp10_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_299 <|
  hr
private theorem ltS210b_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      10 60 1
      50475 2048 ltS210b_sp10_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp10_345 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210b_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      10 60 1
      11 1 ltS210b_sp10_boxes = true :=
  ltS210b_sp10_ok_s0 <|
  ltS210b_sp10_ok_s1 <|
  ltS210b_sp10_ok_s2 <|
  ltS210b_sp10_ok_s3 <|
  ltS210b_sp10_ok_s4 <|
  ltS210b_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
