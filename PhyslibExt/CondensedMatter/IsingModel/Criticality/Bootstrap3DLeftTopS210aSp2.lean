/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210aCore

/-!
# Single Spin Chunk 2 for `[0.505940, 0.505980] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS210a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210a_sp6_0 :
    ltS210a_boxOk 6 ⟨3584, 3585, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_1 :
    ltS210a_boxOk 6 ⟨3585, 3586, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_2 :
    ltS210a_boxOk 6 ⟨7172, 7173, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_3 :
    ltS210a_boxOk 6 ⟨7173, 7174, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_4 :
    ltS210a_boxOk 6 ⟨7174, 7175, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_5 :
    ltS210a_boxOk 6 ⟨7175, 7176, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_6 :
    ltS210a_boxOk 6 ⟨7176, 7177, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_7 :
    ltS210a_boxOk 6 ⟨7177, 7178, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_8 :
    ltS210a_boxOk 6 ⟨14356, 14357, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_9 :
    ltS210a_boxOk 6 ⟨14357, 14358, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_10 :
    ltS210a_boxOk 6 ⟨14358, 14359, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_11 :
    ltS210a_boxOk 6 ⟨14359, 14360, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_12 :
    ltS210a_boxOk 6 ⟨14360, 14361, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_13 :
    ltS210a_boxOk 6 ⟨14361, 14362, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_14 :
    ltS210a_boxOk 6 ⟨7181, 7182, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_15 :
    ltS210a_boxOk 6 ⟨7182, 7183, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_16 :
    ltS210a_boxOk 6 ⟨7183, 7184, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_17 :
    ltS210a_boxOk 6 ⟨7184, 7185, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_18 :
    ltS210a_boxOk 6 ⟨7185, 7186, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_19 :
    ltS210a_boxOk 6 ⟨3593, 3594, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_20 :
    ltS210a_boxOk 6 ⟨3594, 3595, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_21 :
    ltS210a_boxOk 6 ⟨3595, 3596, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_22 :
    ltS210a_boxOk 6 ⟨3596, 3597, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_23 :
    ltS210a_boxOk 6 ⟨3597, 3598, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_24 :
    ltS210a_boxOk 6 ⟨3598, 3599, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_25 :
    ltS210a_boxOk 6 ⟨3599, 3601, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_26 :
    ltS210a_boxOk 6 ⟨3601, 3603, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_27 :
    ltS210a_boxOk 6 ⟨3603, 3605, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_28 :
    ltS210a_boxOk 6 ⟨3605, 3607, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_29 :
    ltS210a_boxOk 6 ⟨3607, 3609, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_30 :
    ltS210a_boxOk 6 ⟨3609, 3611, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_31 :
    ltS210a_boxOk 6 ⟨3611, 3613, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_32 :
    ltS210a_boxOk 6 ⟨3613, 3615, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_33 :
    ltS210a_boxOk 6 ⟨3615, 3617, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_34 :
    ltS210a_boxOk 6 ⟨3617, 3621, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_35 :
    ltS210a_boxOk 6 ⟨3621, 3625, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_36 :
    ltS210a_boxOk 6 ⟨3625, 3629, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_37 :
    ltS210a_boxOk 6 ⟨3629, 3633, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_38 :
    ltS210a_boxOk 6 ⟨3633, 3637, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_39 :
    ltS210a_boxOk 6 ⟨3637, 3641, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_40 :
    ltS210a_boxOk 6 ⟨3641, 3645, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_41 :
    ltS210a_boxOk 6 ⟨3645, 3649, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_42 :
    ltS210a_boxOk 6 ⟨3649, 3653, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_43 :
    ltS210a_boxOk 6 ⟨3653, 3657, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_44 :
    ltS210a_boxOk 6 ⟨3657, 3661, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_45 :
    ltS210a_boxOk 6 ⟨3661, 3665, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_46 :
    ltS210a_boxOk 6 ⟨3665, 3669, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_47 :
    ltS210a_boxOk 6 ⟨3669, 3677, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_48 :
    ltS210a_boxOk 6 ⟨3677, 3685, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_49 :
    ltS210a_boxOk 6 ⟨3685, 3693, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_50 :
    ltS210a_boxOk 6 ⟨3693, 3701, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_51 :
    ltS210a_boxOk 6 ⟨3701, 3709, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_52 :
    ltS210a_boxOk 6 ⟨3709, 3717, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_53 :
    ltS210a_boxOk 6 ⟨3717, 3725, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_54 :
    ltS210a_boxOk 6 ⟨3725, 3733, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_55 :
    ltS210a_boxOk 6 ⟨3733, 3741, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_56 :
    ltS210a_boxOk 6 ⟨3741, 3749, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_57 :
    ltS210a_boxOk 6 ⟨3749, 3757, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_58 :
    ltS210a_boxOk 6 ⟨3757, 3765, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_59 :
    ltS210a_boxOk 6 ⟨3765, 3773, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_60 :
    ltS210a_boxOk 6 ⟨3773, 3781, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_61 :
    ltS210a_boxOk 6 ⟨3781, 3789, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_62 :
    ltS210a_boxOk 6 ⟨3789, 3797, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_63 :
    ltS210a_boxOk 6 ⟨3797, 3805, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_64 :
    ltS210a_boxOk 6 ⟨3805, 3813, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_65 :
    ltS210a_boxOk 6 ⟨3813, 3821, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_66 :
    ltS210a_boxOk 6 ⟨3821, 3829, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_67 :
    ltS210a_boxOk 6 ⟨3829, 3837, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_68 :
    ltS210a_boxOk 6 ⟨3837, 3845, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_69 :
    ltS210a_boxOk 6 ⟨3845, 3853, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_70 :
    ltS210a_boxOk 6 ⟨3853, 3861, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_71 :
    ltS210a_boxOk 6 ⟨3861, 3869, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_72 :
    ltS210a_boxOk 6 ⟨3869, 3877, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_73 :
    ltS210a_boxOk 6 ⟨3877, 3885, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_74 :
    ltS210a_boxOk 6 ⟨3885, 3893, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_75 :
    ltS210a_boxOk 6 ⟨3893, 3901, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_76 :
    ltS210a_boxOk 6 ⟨3901, 3917, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_77 :
    ltS210a_boxOk 6 ⟨3917, 3933, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_78 :
    ltS210a_boxOk 6 ⟨3933, 3949, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_79 :
    ltS210a_boxOk 6 ⟨3949, 3965, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_80 :
    ltS210a_boxOk 6 ⟨3965, 3981, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_81 :
    ltS210a_boxOk 6 ⟨3981, 3997, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_82 :
    ltS210a_boxOk 6 ⟨3997, 4013, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_83 :
    ltS210a_boxOk 6 ⟨4013, 4029, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_84 :
    ltS210a_boxOk 6 ⟨4029, 4045, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_85 :
    ltS210a_boxOk 6 ⟨4045, 4061, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_86 :
    ltS210a_boxOk 6 ⟨4061, 4077, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_87 :
    ltS210a_boxOk 6 ⟨4077, 4093, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_88 :
    ltS210a_boxOk 6 ⟨4093, 4109, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_89 :
    ltS210a_boxOk 6 ⟨4109, 4125, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_90 :
    ltS210a_boxOk 6 ⟨4125, 4141, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_91 :
    ltS210a_boxOk 6 ⟨4141, 4157, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_92 :
    ltS210a_boxOk 6 ⟨4157, 4173, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_93 :
    ltS210a_boxOk 6 ⟨4173, 4189, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_94 :
    ltS210a_boxOk 6 ⟨4189, 4205, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_95 :
    ltS210a_boxOk 6 ⟨4205, 4221, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_96 :
    ltS210a_boxOk 6 ⟨4221, 4237, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_97 :
    ltS210a_boxOk 6 ⟨4237, 4253, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_98 :
    ltS210a_boxOk 6 ⟨4253, 4269, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_99 :
    ltS210a_boxOk 6 ⟨4269, 4285, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_100 :
    ltS210a_boxOk 6 ⟨4285, 4301, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_101 :
    ltS210a_boxOk 6 ⟨4301, 4317, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_102 :
    ltS210a_boxOk 6 ⟨4317, 4333, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_103 :
    ltS210a_boxOk 6 ⟨4333, 4349, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_104 :
    ltS210a_boxOk 6 ⟨4349, 4365, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_105 :
    ltS210a_boxOk 6 ⟨4365, 4381, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_106 :
    ltS210a_boxOk 6 ⟨4381, 4397, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_107 :
    ltS210a_boxOk 6 ⟨4397, 4413, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_108 :
    ltS210a_boxOk 6 ⟨4413, 4429, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_109 :
    ltS210a_boxOk 6 ⟨4429, 4445, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_110 :
    ltS210a_boxOk 6 ⟨4445, 4453, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_111 :
    ltS210a_boxOk 6 ⟨4453, 4461, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_112 :
    ltS210a_boxOk 6 ⟨4461, 4469, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_113 :
    ltS210a_boxOk 6 ⟨4469, 4477, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_114 :
    ltS210a_boxOk 6 ⟨4477, 4485, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_115 :
    ltS210a_boxOk 6 ⟨4485, 4493, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_116 :
    ltS210a_boxOk 6 ⟨4493, 4501, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_117 :
    ltS210a_boxOk 6 ⟨4501, 4509, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_118 :
    ltS210a_boxOk 6 ⟨4509, 4517, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_119 :
    ltS210a_boxOk 6 ⟨4517, 4525, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_120 :
    ltS210a_boxOk 6 ⟨4525, 4533, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_121 :
    ltS210a_boxOk 6 ⟨4533, 4541, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_122 :
    ltS210a_boxOk 6 ⟨4541, 4549, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_123 :
    ltS210a_boxOk 6 ⟨4549, 4557, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_124 :
    ltS210a_boxOk 6 ⟨4557, 4565, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_125 :
    ltS210a_boxOk 6 ⟨4565, 4573, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_126 :
    ltS210a_boxOk 6 ⟨4573, 4581, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_127 :
    ltS210a_boxOk 6 ⟨4581, 4589, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_128 :
    ltS210a_boxOk 6 ⟨4589, 4597, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_129 :
    ltS210a_boxOk 6 ⟨4597, 4605, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_130 :
    ltS210a_boxOk 6 ⟨4605, 4613, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_131 :
    ltS210a_boxOk 6 ⟨4613, 4621, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_132 :
    ltS210a_boxOk 6 ⟨4621, 4629, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_133 :
    ltS210a_boxOk 6 ⟨4629, 4637, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_134 :
    ltS210a_boxOk 6 ⟨4637, 4645, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_135 :
    ltS210a_boxOk 6 ⟨4645, 4653, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_136 :
    ltS210a_boxOk 6 ⟨4653, 4661, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_137 :
    ltS210a_boxOk 6 ⟨4661, 4669, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_138 :
    ltS210a_boxOk 6 ⟨4669, 4677, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_139 :
    ltS210a_boxOk 6 ⟨4677, 4685, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_140 :
    ltS210a_boxOk 6 ⟨4685, 4693, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_141 :
    ltS210a_boxOk 6 ⟨4693, 4701, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_142 :
    ltS210a_boxOk 6 ⟨4701, 4709, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_143 :
    ltS210a_boxOk 6 ⟨4709, 4717, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_144 :
    ltS210a_boxOk 6 ⟨4717, 4725, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_145 :
    ltS210a_boxOk 6 ⟨4725, 4733, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_146 :
    ltS210a_boxOk 6 ⟨4733, 4741, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_147 :
    ltS210a_boxOk 6 ⟨4741, 4749, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_148 :
    ltS210a_boxOk 6 ⟨4749, 4757, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_149 :
    ltS210a_boxOk 6 ⟨4757, 4765, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_150 :
    ltS210a_boxOk 6 ⟨4765, 4773, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_151 :
    ltS210a_boxOk 6 ⟨4773, 4781, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_152 :
    ltS210a_boxOk 6 ⟨4781, 4789, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_153 :
    ltS210a_boxOk 6 ⟨4789, 4797, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_154 :
    ltS210a_boxOk 6 ⟨4797, 4805, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_155 :
    ltS210a_boxOk 6 ⟨4805, 4813, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_156 :
    ltS210a_boxOk 6 ⟨4813, 4821, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_157 :
    ltS210a_boxOk 6 ⟨4821, 4829, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_158 :
    ltS210a_boxOk 6 ⟨4829, 4837, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_159 :
    ltS210a_boxOk 6 ⟨4837, 4841, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_160 :
    ltS210a_boxOk 6 ⟨4841, 4845, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_161 :
    ltS210a_boxOk 6 ⟨4845, 4849, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_162 :
    ltS210a_boxOk 6 ⟨4849, 4853, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_163 :
    ltS210a_boxOk 6 ⟨4853, 4857, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_164 :
    ltS210a_boxOk 6 ⟨4857, 4861, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_165 :
    ltS210a_boxOk 6 ⟨4861, 4865, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_166 :
    ltS210a_boxOk 6 ⟨4865, 4869, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_167 :
    ltS210a_boxOk 6 ⟨4869, 4873, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_168 :
    ltS210a_boxOk 6 ⟨4873, 4877, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_169 :
    ltS210a_boxOk 6 ⟨4877, 4881, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_170 :
    ltS210a_boxOk 6 ⟨4881, 4885, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_171 :
    ltS210a_boxOk 6 ⟨4885, 4889, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_172 :
    ltS210a_boxOk 6 ⟨4889, 4893, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_173 :
    ltS210a_boxOk 6 ⟨4893, 4897, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_174 :
    ltS210a_boxOk 6 ⟨4897, 4901, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_175 :
    ltS210a_boxOk 6 ⟨4901, 4905, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_176 :
    ltS210a_boxOk 6 ⟨4905, 4909, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_177 :
    ltS210a_boxOk 6 ⟨4909, 4913, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_178 :
    ltS210a_boxOk 6 ⟨4913, 4917, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_179 :
    ltS210a_boxOk 6 ⟨4917, 4921, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_180 :
    ltS210a_boxOk 6 ⟨4921, 4925, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_181 :
    ltS210a_boxOk 6 ⟨4925, 4929, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_182 :
    ltS210a_boxOk 6 ⟨4929, 4933, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_183 :
    ltS210a_boxOk 6 ⟨4933, 4937, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_184 :
    ltS210a_boxOk 6 ⟨4937, 4941, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_185 :
    ltS210a_boxOk 6 ⟨4941, 4945, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_186 :
    ltS210a_boxOk 6 ⟨4945, 4949, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_187 :
    ltS210a_boxOk 6 ⟨4949, 4951, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_188 :
    ltS210a_boxOk 6 ⟨4951, 4953, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_189 :
    ltS210a_boxOk 6 ⟨4953, 4955, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_190 :
    ltS210a_boxOk 6 ⟨4955, 4957, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_191 :
    ltS210a_boxOk 6 ⟨4957, 4959, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_192 :
    ltS210a_boxOk 6 ⟨4959, 4961, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_193 :
    ltS210a_boxOk 6 ⟨4961, 4963, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_194 :
    ltS210a_boxOk 6 ⟨4963, 4965, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_195 :
    ltS210a_boxOk 6 ⟨4965, 4967, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_196 :
    ltS210a_boxOk 6 ⟨4967, 4969, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_197 :
    ltS210a_boxOk 6 ⟨4969, 4971, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_198 :
    ltS210a_boxOk 6 ⟨4971, 4973, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_199 :
    ltS210a_boxOk 6 ⟨4973, 4975, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_200 :
    ltS210a_boxOk 6 ⟨4975, 4977, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_201 :
    ltS210a_boxOk 6 ⟨4977, 4979, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_202 :
    ltS210a_boxOk 6 ⟨4979, 4981, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_203 :
    ltS210a_boxOk 6 ⟨4981, 4983, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_204 :
    ltS210a_boxOk 6 ⟨4983, 4985, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_205 :
    ltS210a_boxOk 6 ⟨4985, 4987, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_206 :
    ltS210a_boxOk 6 ⟨4987, 4989, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_207 :
    ltS210a_boxOk 6 ⟨4989, 4991, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_208 :
    ltS210a_boxOk 6 ⟨4991, 4993, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_209 :
    ltS210a_boxOk 6 ⟨4993, 4995, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_210 :
    ltS210a_boxOk 6 ⟨4995, 4996, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_211 :
    ltS210a_boxOk 6 ⟨4996, 4997, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_212 :
    ltS210a_boxOk 6 ⟨4997, 4998, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_213 :
    ltS210a_boxOk 6 ⟨4998, 4999, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_214 :
    ltS210a_boxOk 6 ⟨4999, 5000, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_215 :
    ltS210a_boxOk 6 ⟨5000, 5001, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_216 :
    ltS210a_boxOk 6 ⟨5001, 5002, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_217 :
    ltS210a_boxOk 6 ⟨5002, 5003, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_218 :
    ltS210a_boxOk 6 ⟨5003, 5004, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_219 :
    ltS210a_boxOk 6 ⟨5004, 5005, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_220 :
    ltS210a_boxOk 6 ⟨5005, 5006, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_221 :
    ltS210a_boxOk 6 ⟨5006, 5007, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_222 :
    ltS210a_boxOk 6 ⟨5007, 5008, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_223 :
    ltS210a_boxOk 6 ⟨5008, 5009, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_224 :
    ltS210a_boxOk 6 ⟨5009, 5010, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_225 :
    ltS210a_boxOk 6 ⟨5010, 5011, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_226 :
    ltS210a_boxOk 6 ⟨5011, 5012, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_227 :
    ltS210a_boxOk 6 ⟨5012, 5013, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_228 :
    ltS210a_boxOk 6 ⟨5013, 5014, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_229 :
    ltS210a_boxOk 6 ⟨5014, 5015, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_230 :
    ltS210a_boxOk 6 ⟨5015, 5016, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_231 :
    ltS210a_boxOk 6 ⟨5016, 5017, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_232 :
    ltS210a_boxOk 6 ⟨5017, 5018, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_233 :
    ltS210a_boxOk 6 ⟨5018, 5019, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_234 :
    ltS210a_boxOk 6 ⟨5019, 5020, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_235 :
    ltS210a_boxOk 6 ⟨2510, 2511, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_236 :
    ltS210a_boxOk 6 ⟨2511, 2512, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_237 :
    ltS210a_boxOk 6 ⟨2512, 2513, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_238 :
    ltS210a_boxOk 6 ⟨2513, 2514, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_239 :
    ltS210a_boxOk 6 ⟨2514, 2515, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_240 :
    ltS210a_boxOk 6 ⟨2515, 2516, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_241 :
    ltS210a_boxOk 6 ⟨2516, 2517, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_242 :
    ltS210a_boxOk 6 ⟨2517, 2518, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_243 :
    ltS210a_boxOk 6 ⟨2518, 2519, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_244 :
    ltS210a_boxOk 6 ⟨2519, 2520, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_245 :
    ltS210a_boxOk 6 ⟨2520, 2521, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_246 :
    ltS210a_boxOk 6 ⟨2521, 2522, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_247 :
    ltS210a_boxOk 6 ⟨2522, 2523, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_248 :
    ltS210a_boxOk 6 ⟨2523, 2524, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_249 :
    ltS210a_boxOk 6 ⟨2524, 2525, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_250 :
    ltS210a_boxOk 6 ⟨2525, 2526, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_251 :
    ltS210a_boxOk 6 ⟨2526, 2527, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_252 :
    ltS210a_boxOk 6 ⟨2527, 2528, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_253 :
    ltS210a_boxOk 6 ⟨2528, 2529, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_254 :
    ltS210a_boxOk 6 ⟨2529, 2530, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_255 :
    ltS210a_boxOk 6 ⟨2530, 2531, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_256 :
    ltS210a_boxOk 6 ⟨2531, 2532, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_257 :
    ltS210a_boxOk 6 ⟨1266, 1267, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_258 :
    ltS210a_boxOk 6 ⟨1267, 1268, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_259 :
    ltS210a_boxOk 6 ⟨1268, 1269, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_260 :
    ltS210a_boxOk 6 ⟨1269, 1270, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_261 :
    ltS210a_boxOk 6 ⟨1270, 1271, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_262 :
    ltS210a_boxOk 6 ⟨1271, 1272, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_263 :
    ltS210a_boxOk 6 ⟨1272, 1273, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_264 :
    ltS210a_boxOk 6 ⟨1273, 1274, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_265 :
    ltS210a_boxOk 6 ⟨1274, 1275, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_266 :
    ltS210a_boxOk 6 ⟨1275, 1276, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_267 :
    ltS210a_boxOk 6 ⟨1276, 1277, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_268 :
    ltS210a_boxOk 6 ⟨1277, 1278, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_269 :
    ltS210a_boxOk 6 ⟨1278, 1279, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_270 :
    ltS210a_boxOk 6 ⟨1279, 1280, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_271 :
    ltS210a_boxOk 6 ⟨1280, 1281, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_272 :
    ltS210a_boxOk 6 ⟨1281, 1282, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_273 :
    ltS210a_boxOk 6 ⟨1282, 1283, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_274 :
    ltS210a_boxOk 6 ⟨1283, 1284, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_275 :
    ltS210a_boxOk 6 ⟨1284, 1285, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_276 :
    ltS210a_boxOk 6 ⟨1285, 1286, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_277 :
    ltS210a_boxOk 6 ⟨1286, 1287, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_278 :
    ltS210a_boxOk 6 ⟨1287, 1288, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_279 :
    ltS210a_boxOk 6 ⟨1288, 1289, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_280 :
    ltS210a_boxOk 6 ⟨1289, 1290, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_281 :
    ltS210a_boxOk 6 ⟨1290, 1291, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_282 :
    ltS210a_boxOk 6 ⟨1291, 1292, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_283 :
    ltS210a_boxOk 6 ⟨646, 647, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_284 :
    ltS210a_boxOk 6 ⟨647, 648, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_285 :
    ltS210a_boxOk 6 ⟨648, 649, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_286 :
    ltS210a_boxOk 6 ⟨649, 650, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_287 :
    ltS210a_boxOk 6 ⟨650, 651, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_288 :
    ltS210a_boxOk 6 ⟨651, 652, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_289 :
    ltS210a_boxOk 6 ⟨652, 653, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_290 :
    ltS210a_boxOk 6 ⟨653, 654, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_291 :
    ltS210a_boxOk 6 ⟨654, 655, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_292 :
    ltS210a_boxOk 6 ⟨655, 656, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_293 :
    ltS210a_boxOk 6 ⟨656, 657, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_294 :
    ltS210a_boxOk 6 ⟨657, 658, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_295 :
    ltS210a_boxOk 6 ⟨658, 659, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_296 :
    ltS210a_boxOk 6 ⟨659, 660, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_297 :
    ltS210a_boxOk 6 ⟨660, 661, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_298 :
    ltS210a_boxOk 6 ⟨661, 662, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_299 :
    ltS210a_boxOk 6 ⟨662, 663, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_300 :
    ltS210a_boxOk 6 ⟨663, 664, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_301 :
    ltS210a_boxOk 6 ⟨664, 665, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_302 :
    ltS210a_boxOk 6 ⟨665, 666, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_303 :
    ltS210a_boxOk 6 ⟨666, 667, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_304 :
    ltS210a_boxOk 6 ⟨667, 668, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_305 :
    ltS210a_boxOk 6 ⟨668, 669, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_306 :
    ltS210a_boxOk 6 ⟨669, 670, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_307 :
    ltS210a_boxOk 6 ⟨670, 671, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_308 :
    ltS210a_boxOk 6 ⟨671, 672, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_309 :
    ltS210a_boxOk 6 ⟨672, 673, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_310 :
    ltS210a_boxOk 6 ⟨673, 674, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_311 :
    ltS210a_boxOk 6 ⟨674, 675, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_312 :
    ltS210a_boxOk 6 ⟨675, 676, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_313 :
    ltS210a_boxOk 6 ⟨676, 677, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_314 :
    ltS210a_boxOk 6 ⟨677, 678, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_315 :
    ltS210a_boxOk 6 ⟨678, 679, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_316 :
    ltS210a_boxOk 6 ⟨679, 680, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_317 :
    ltS210a_boxOk 6 ⟨340, 341, 32, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_318 :
    ltS210a_boxOk 6 ⟨341, 342, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_319 :
    ltS210a_boxOk 6 ⟨342, 343, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_320 :
    ltS210a_boxOk 6 ⟨343, 344, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_321 :
    ltS210a_boxOk 6 ⟨344, 345, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_322 :
    ltS210a_boxOk 6 ⟨345, 346, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_323 :
    ltS210a_boxOk 6 ⟨346, 347, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_324 :
    ltS210a_boxOk 6 ⟨347, 348, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_325 :
    ltS210a_boxOk 6 ⟨348, 349, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_326 :
    ltS210a_boxOk 6 ⟨349, 350, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_327 :
    ltS210a_boxOk 6 ⟨350, 351, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_328 :
    ltS210a_boxOk 6 ⟨351, 352, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_329 :
    ltS210a_boxOk 6 ⟨352, 353, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_330 :
    ltS210a_boxOk 6 ⟨353, 354, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_331 :
    ltS210a_boxOk 6 ⟨354, 355, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_332 :
    ltS210a_boxOk 6 ⟨355, 356, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_333 :
    ltS210a_boxOk 6 ⟨356, 357, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_334 :
    ltS210a_boxOk 6 ⟨357, 358, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_335 :
    ltS210a_boxOk 6 ⟨358, 359, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_336 :
    ltS210a_boxOk 6 ⟨359, 360, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_337 :
    ltS210a_boxOk 6 ⟨360, 361, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_338 :
    ltS210a_boxOk 6 ⟨361, 362, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_339 :
    ltS210a_boxOk 6 ⟨362, 363, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_340 :
    ltS210a_boxOk 6 ⟨363, 364, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_341 :
    ltS210a_boxOk 6 ⟨364, 365, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_342 :
    ltS210a_boxOk 6 ⟨365, 366, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_343 :
    ltS210a_boxOk 6 ⟨366, 367, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_344 :
    ltS210a_boxOk 6 ⟨367, 368, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_345 :
    ltS210a_boxOk 6 ⟨368, 369, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_346 :
    ltS210a_boxOk 6 ⟨369, 370, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_347 :
    ltS210a_boxOk 6 ⟨370, 371, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_348 :
    ltS210a_boxOk 6 ⟨371, 372, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_349 :
    ltS210a_boxOk 6 ⟨372, 373, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_350 :
    ltS210a_boxOk 6 ⟨373, 374, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_351 :
    ltS210a_boxOk 6 ⟨374, 375, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_352 :
    ltS210a_boxOk 6 ⟨375, 376, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_353 :
    ltS210a_boxOk 6 ⟨376, 377, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_354 :
    ltS210a_boxOk 6 ⟨377, 378, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_355 :
    ltS210a_boxOk 6 ⟨378, 379, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_356 :
    ltS210a_boxOk 6 ⟨379, 381, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_357 :
    ltS210a_boxOk 6 ⟨381, 383, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_358 :
    ltS210a_boxOk 6 ⟨383, 385, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_359 :
    ltS210a_boxOk 6 ⟨385, 387, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_360 :
    ltS210a_boxOk 6 ⟨387, 389, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_361 :
    ltS210a_boxOk 6 ⟨389, 391, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_362 :
    ltS210a_boxOk 6 ⟨391, 393, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_363 :
    ltS210a_boxOk 6 ⟨393, 395, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_364 :
    ltS210a_boxOk 6 ⟨395, 397, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_365 :
    ltS210a_boxOk 6 ⟨397, 399, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_366 :
    ltS210a_boxOk 6 ⟨399, 401, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_367 :
    ltS210a_boxOk 6 ⟨401, 403, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_368 :
    ltS210a_boxOk 6 ⟨403, 405, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_369 :
    ltS210a_boxOk 6 ⟨405, 407, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_370 :
    ltS210a_boxOk 6 ⟨407, 409, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_371 :
    ltS210a_boxOk 6 ⟨409, 411, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_372 :
    ltS210a_boxOk 6 ⟨411, 413, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_373 :
    ltS210a_boxOk 6 ⟨413, 415, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_374 :
    ltS210a_boxOk 6 ⟨415, 417, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_375 :
    ltS210a_boxOk 6 ⟨417, 419, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_376 :
    ltS210a_boxOk 6 ⟨419, 421, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_377 :
    ltS210a_boxOk 6 ⟨421, 423, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_378 :
    ltS210a_boxOk 6 ⟨423, 425, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_379 :
    ltS210a_boxOk 6 ⟨425, 427, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_380 :
    ltS210a_boxOk 6 ⟨427, 429, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_381 :
    ltS210a_boxOk 6 ⟨429, 431, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_382 :
    ltS210a_boxOk 6 ⟨431, 433, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_383 :
    ltS210a_boxOk 6 ⟨433, 435, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_384 :
    ltS210a_boxOk 6 ⟨435, 437, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_385 :
    ltS210a_boxOk 6 ⟨437, 439, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_386 :
    ltS210a_boxOk 6 ⟨439, 441, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_387 :
    ltS210a_boxOk 6 ⟨441, 443, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_388 :
    ltS210a_boxOk 6 ⟨443, 445, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_389 :
    ltS210a_boxOk 6 ⟨445, 447, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_390 :
    ltS210a_boxOk 6 ⟨447, 451, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_391 :
    ltS210a_boxOk 6 ⟨451, 455, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_392 :
    ltS210a_boxOk 6 ⟨455, 459, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_393 :
    ltS210a_boxOk 6 ⟨459, 463, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_394 :
    ltS210a_boxOk 6 ⟨463, 467, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_395 :
    ltS210a_boxOk 6 ⟨467, 471, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_396 :
    ltS210a_boxOk 6 ⟨471, 475, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_397 :
    ltS210a_boxOk 6 ⟨475, 479, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_398 :
    ltS210a_boxOk 6 ⟨479, 483, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_399 :
    ltS210a_boxOk 6 ⟨483, 487, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_400 :
    ltS210a_boxOk 6 ⟨487, 491, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_401 :
    ltS210a_boxOk 6 ⟨491, 495, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_402 :
    ltS210a_boxOk 6 ⟨495, 499, 32, 23, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_403 :
    ltS210a_boxOk 6 ⟨499, 503, 32, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_404 :
    ltS210a_boxOk 6 ⟨503, 507, 32, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_405 :
    ltS210a_boxOk 6 ⟨507, 511, 32, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_406 :
    ltS210a_boxOk 6 ⟨511, 515, 32, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_407 :
    ltS210a_boxOk 6 ⟨515, 519, 32, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_408 :
    ltS210a_boxOk 6 ⟨519, 523, 32, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_409 :
    ltS210a_boxOk 6 ⟨523, 527, 32, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_410 :
    ltS210a_boxOk 6 ⟨527, 531, 32, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_411 :
    ltS210a_boxOk 6 ⟨531, 535, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_412 :
    ltS210a_boxOk 6 ⟨535, 539, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_413 :
    ltS210a_boxOk 6 ⟨539, 543, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_414 :
    ltS210a_boxOk 6 ⟨543, 547, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_415 :
    ltS210a_boxOk 6 ⟨547, 551, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_416 :
    ltS210a_boxOk 6 ⟨551, 555, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_417 :
    ltS210a_boxOk 6 ⟨555, 563, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_418 :
    ltS210a_boxOk 6 ⟨563, 571, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_419 :
    ltS210a_boxOk 6 ⟨571, 579, 32, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_420 :
    ltS210a_boxOk 6 ⟨579, 587, 32, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_421 :
    ltS210a_boxOk 6 ⟨587, 595, 32, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_422 :
    ltS210a_boxOk 6 ⟨595, 603, 32, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_423 :
    ltS210a_boxOk 6 ⟨603, 611, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_424 :
    ltS210a_boxOk 6 ⟨611, 619, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_425 :
    ltS210a_boxOk 6 ⟨619, 627, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_426 :
    ltS210a_boxOk 6 ⟨627, 635, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_427 :
    ltS210a_boxOk 6 ⟨635, 643, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_428 :
    ltS210a_boxOk 6 ⟨643, 651, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_429 :
    ltS210a_boxOk 6 ⟨651, 659, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_430 :
    ltS210a_boxOk 6 ⟨659, 667, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_431 :
    ltS210a_boxOk 6 ⟨667, 675, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_432 :
    ltS210a_boxOk 6 ⟨675, 683, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_433 :
    ltS210a_boxOk 6 ⟨683, 691, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_434 :
    ltS210a_boxOk 6 ⟨691, 699, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_435 :
    ltS210a_boxOk 6 ⟨699, 707, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_436 :
    ltS210a_boxOk 6 ⟨707, 715, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_437 :
    ltS210a_boxOk 6 ⟨715, 723, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_438 :
    ltS210a_boxOk 6 ⟨723, 731, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_439 :
    ltS210a_boxOk 6 ⟨731, 739, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_440 :
    ltS210a_boxOk 6 ⟨739, 755, 32, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_441 :
    ltS210a_boxOk 6 ⟨755, 771, 32, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_442 :
    ltS210a_boxOk 6 ⟨771, 787, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_443 :
    ltS210a_boxOk 6 ⟨787, 803, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_444 :
    ltS210a_boxOk 6 ⟨803, 819, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_445 :
    ltS210a_boxOk 6 ⟨819, 835, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_446 :
    ltS210a_boxOk 6 ⟨835, 851, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_447 :
    ltS210a_boxOk 6 ⟨851, 867, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_448 :
    ltS210a_boxOk 6 ⟨867, 883, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_449 :
    ltS210a_boxOk 6 ⟨883, 899, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_450 :
    ltS210a_boxOk 6 ⟨899, 915, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_451 :
    ltS210a_boxOk 6 ⟨915, 931, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_452 :
    ltS210a_boxOk 6 ⟨931, 947, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_453 :
    ltS210a_boxOk 6 ⟨947, 963, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_454 :
    ltS210a_boxOk 6 ⟨963, 979, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_455 :
    ltS210a_boxOk 6 ⟨979, 995, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_456 :
    ltS210a_boxOk 6 ⟨995, 1011, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_457 :
    ltS210a_boxOk 6 ⟨1011, 1027, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_458 :
    ltS210a_boxOk 6 ⟨1027, 1043, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_459 :
    ltS210a_boxOk 6 ⟨1043, 1059, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_460 :
    ltS210a_boxOk 6 ⟨1059, 1075, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_461 :
    ltS210a_boxOk 6 ⟨1075, 1107, 32, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_462 :
    ltS210a_boxOk 6 ⟨1107, 1139, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_463 :
    ltS210a_boxOk 6 ⟨1139, 1171, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_464 :
    ltS210a_boxOk 6 ⟨1171, 1203, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_465 :
    ltS210a_boxOk 6 ⟨1203, 1235, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_466 :
    ltS210a_boxOk 6 ⟨1235, 1267, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_467 :
    ltS210a_boxOk 6 ⟨1267, 1299, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_468 :
    ltS210a_boxOk 6 ⟨1299, 1331, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_469 :
    ltS210a_boxOk 6 ⟨1331, 1363, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_470 :
    ltS210a_boxOk 6 ⟨1363, 1395, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_471 :
    ltS210a_boxOk 6 ⟨1395, 1427, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_472 :
    ltS210a_boxOk 6 ⟨1427, 1459, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_473 :
    ltS210a_boxOk 6 ⟨1459, 1491, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_474 :
    ltS210a_boxOk 6 ⟨1491, 1523, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_475 :
    ltS210a_boxOk 6 ⟨1523, 1555, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_476 :
    ltS210a_boxOk 6 ⟨1555, 1587, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_477 :
    ltS210a_boxOk 6 ⟨1587, 1619, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_478 :
    ltS210a_boxOk 6 ⟨1619, 1651, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_479 :
    ltS210a_boxOk 6 ⟨1651, 1683, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_480 :
    ltS210a_boxOk 6 ⟨1683, 1715, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_481 :
    ltS210a_boxOk 6 ⟨1715, 1747, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_482 :
    ltS210a_boxOk 6 ⟨1747, 1811, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_483 :
    ltS210a_boxOk 6 ⟨3622, 3731, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_484 :
    ltS210a_boxOk 6 ⟨3731, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      3773 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      7 1 (ltS210a_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_59 <|
  hr
private theorem ltS210a_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      4525 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      3773 512 (ltS210a_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_119 <|
  hr
private theorem ltS210a_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      4921 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      4525 512 (ltS210a_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_179 <|
  hr
private theorem ltS210a_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      2515 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      4921 512 (ltS210a_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_239 <|
  hr
private theorem ltS210a_sp6_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      663 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      2515 256 (ltS210a_sp6_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_299 <|
  hr
private theorem ltS210a_sp6_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      387 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      663 64 (ltS210a_sp6_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_359 <|
  hr
private theorem ltS210a_sp6_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      579 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      387 32 (ltS210a_sp6_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_419 <|
  hr
private theorem ltS210a_sp6_ok_s7 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      1683 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      579 32 (ltS210a_sp6_boxes_c7 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_472 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_473 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_474 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_475 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_476 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_477 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_478 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_479 <|
  hr
private theorem ltS210a_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      1683 32 ltS210a_sp6_boxes_c8 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_480 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_481 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_482 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_483 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp6_484 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210a_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      6 60 1
      7 1 ltS210a_sp6_boxes = true :=
  ltS210a_sp6_ok_s0 <|
  ltS210a_sp6_ok_s1 <|
  ltS210a_sp6_ok_s2 <|
  ltS210a_sp6_ok_s3 <|
  ltS210a_sp6_ok_s4 <|
  ltS210a_sp6_ok_s5 <|
  ltS210a_sp6_ok_s6 <|
  ltS210a_sp6_ok_s7 <|
  ltS210a_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
