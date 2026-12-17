/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS21Core

/-!
# Single Spin Chunk 5 for `[0.5035, 0.5040] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS21` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS21_sp12_0 :
    ltS21_boxOk 12 ⟨3328, 3329, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_1 :
    ltS21_boxOk 12 ⟨3329, 3331, 256, 24, 8, 2⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_2 :
    ltS21_boxOk 12 ⟨3331, 3333, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_3 :
    ltS21_boxOk 12 ⟨3333, 3335, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_4 :
    ltS21_boxOk 12 ⟨3335, 3337, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_5 :
    ltS21_boxOk 12 ⟨3337, 3339, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_6 :
    ltS21_boxOk 12 ⟨3339, 3341, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_7 :
    ltS21_boxOk 12 ⟨3341, 3343, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_8 :
    ltS21_boxOk 12 ⟨3343, 3345, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_9 :
    ltS21_boxOk 12 ⟨3345, 3347, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_10 :
    ltS21_boxOk 12 ⟨3347, 3351, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_11 :
    ltS21_boxOk 12 ⟨3351, 3355, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_12 :
    ltS21_boxOk 12 ⟨3355, 3359, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_13 :
    ltS21_boxOk 12 ⟨3359, 3363, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_14 :
    ltS21_boxOk 12 ⟨3363, 3367, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_15 :
    ltS21_boxOk 12 ⟨3367, 3371, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_16 :
    ltS21_boxOk 12 ⟨3371, 3375, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_17 :
    ltS21_boxOk 12 ⟨3375, 3379, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_18 :
    ltS21_boxOk 12 ⟨3379, 3383, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_19 :
    ltS21_boxOk 12 ⟨3383, 3387, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_20 :
    ltS21_boxOk 12 ⟨3387, 3391, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_21 :
    ltS21_boxOk 12 ⟨3391, 3395, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_22 :
    ltS21_boxOk 12 ⟨3395, 3399, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_23 :
    ltS21_boxOk 12 ⟨3399, 3403, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_24 :
    ltS21_boxOk 12 ⟨3403, 3407, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_25 :
    ltS21_boxOk 12 ⟨3407, 3411, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_26 :
    ltS21_boxOk 12 ⟨3411, 3415, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_27 :
    ltS21_boxOk 12 ⟨3415, 3419, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_28 :
    ltS21_boxOk 12 ⟨3419, 3423, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_29 :
    ltS21_boxOk 12 ⟨3423, 3427, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_30 :
    ltS21_boxOk 12 ⟨3427, 3431, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_31 :
    ltS21_boxOk 12 ⟨3431, 3435, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_32 :
    ltS21_boxOk 12 ⟨3435, 3439, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_33 :
    ltS21_boxOk 12 ⟨3439, 3443, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_34 :
    ltS21_boxOk 12 ⟨3443, 3447, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_35 :
    ltS21_boxOk 12 ⟨3447, 3451, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_36 :
    ltS21_boxOk 12 ⟨3451, 3455, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_37 :
    ltS21_boxOk 12 ⟨3455, 3459, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_38 :
    ltS21_boxOk 12 ⟨3459, 3463, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_39 :
    ltS21_boxOk 12 ⟨3463, 3471, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_40 :
    ltS21_boxOk 12 ⟨3471, 3479, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_41 :
    ltS21_boxOk 12 ⟨3479, 3487, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_42 :
    ltS21_boxOk 12 ⟨3487, 3495, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_43 :
    ltS21_boxOk 12 ⟨3495, 3503, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_44 :
    ltS21_boxOk 12 ⟨3503, 3511, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_45 :
    ltS21_boxOk 12 ⟨3511, 3519, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_46 :
    ltS21_boxOk 12 ⟨3519, 3527, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_47 :
    ltS21_boxOk 12 ⟨3527, 3535, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_48 :
    ltS21_boxOk 12 ⟨3535, 3543, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_49 :
    ltS21_boxOk 12 ⟨3543, 3551, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_50 :
    ltS21_boxOk 12 ⟨3551, 3559, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_51 :
    ltS21_boxOk 12 ⟨3559, 3567, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_52 :
    ltS21_boxOk 12 ⟨3567, 3575, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_53 :
    ltS21_boxOk 12 ⟨3575, 3583, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_54 :
    ltS21_boxOk 12 ⟨3583, 3591, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_55 :
    ltS21_boxOk 12 ⟨3591, 3599, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_56 :
    ltS21_boxOk 12 ⟨3599, 3607, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_57 :
    ltS21_boxOk 12 ⟨3607, 3615, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_58 :
    ltS21_boxOk 12 ⟨3615, 3623, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_59 :
    ltS21_boxOk 12 ⟨3623, 3631, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_60 :
    ltS21_boxOk 12 ⟨3631, 3639, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_61 :
    ltS21_boxOk 12 ⟨3639, 3647, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_62 :
    ltS21_boxOk 12 ⟨3647, 3655, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_63 :
    ltS21_boxOk 12 ⟨3655, 3663, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_64 :
    ltS21_boxOk 12 ⟨3663, 3671, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_65 :
    ltS21_boxOk 12 ⟨3671, 3679, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_66 :
    ltS21_boxOk 12 ⟨3679, 3687, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_67 :
    ltS21_boxOk 12 ⟨3687, 3695, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_68 :
    ltS21_boxOk 12 ⟨3695, 3703, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_69 :
    ltS21_boxOk 12 ⟨3703, 3711, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_70 :
    ltS21_boxOk 12 ⟨3711, 3719, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_71 :
    ltS21_boxOk 12 ⟨3719, 3727, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_72 :
    ltS21_boxOk 12 ⟨3727, 3735, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_73 :
    ltS21_boxOk 12 ⟨3735, 3743, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_74 :
    ltS21_boxOk 12 ⟨3743, 3751, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_75 :
    ltS21_boxOk 12 ⟨3751, 3759, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_76 :
    ltS21_boxOk 12 ⟨3759, 3767, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_77 :
    ltS21_boxOk 12 ⟨3767, 3775, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_78 :
    ltS21_boxOk 12 ⟨3775, 3783, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_79 :
    ltS21_boxOk 12 ⟨3783, 3791, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_80 :
    ltS21_boxOk 12 ⟨3791, 3799, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_81 :
    ltS21_boxOk 12 ⟨3799, 3807, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_82 :
    ltS21_boxOk 12 ⟨3807, 3815, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_83 :
    ltS21_boxOk 12 ⟨3815, 3823, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_84 :
    ltS21_boxOk 12 ⟨3823, 3831, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_85 :
    ltS21_boxOk 12 ⟨3831, 3839, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_86 :
    ltS21_boxOk 12 ⟨3839, 3847, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_87 :
    ltS21_boxOk 12 ⟨3847, 3855, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_88 :
    ltS21_boxOk 12 ⟨3855, 3863, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_89 :
    ltS21_boxOk 12 ⟨3863, 3871, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_90 :
    ltS21_boxOk 12 ⟨3871, 3887, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_91 :
    ltS21_boxOk 12 ⟨3887, 3903, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_92 :
    ltS21_boxOk 12 ⟨3903, 3919, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_93 :
    ltS21_boxOk 12 ⟨3919, 3935, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_94 :
    ltS21_boxOk 12 ⟨3935, 3951, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_95 :
    ltS21_boxOk 12 ⟨3951, 3967, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_96 :
    ltS21_boxOk 12 ⟨3967, 3983, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_97 :
    ltS21_boxOk 12 ⟨3983, 3999, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_98 :
    ltS21_boxOk 12 ⟨3999, 4015, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_99 :
    ltS21_boxOk 12 ⟨4015, 4031, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_100 :
    ltS21_boxOk 12 ⟨4031, 4047, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_101 :
    ltS21_boxOk 12 ⟨4047, 4063, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_102 :
    ltS21_boxOk 12 ⟨4063, 4079, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_103 :
    ltS21_boxOk 12 ⟨4079, 4095, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_104 :
    ltS21_boxOk 12 ⟨4095, 4111, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_105 :
    ltS21_boxOk 12 ⟨4111, 4127, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_106 :
    ltS21_boxOk 12 ⟨4127, 4143, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_107 :
    ltS21_boxOk 12 ⟨4143, 4159, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_108 :
    ltS21_boxOk 12 ⟨4159, 4175, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_109 :
    ltS21_boxOk 12 ⟨4175, 4191, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_110 :
    ltS21_boxOk 12 ⟨4191, 4207, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_111 :
    ltS21_boxOk 12 ⟨4207, 4223, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_112 :
    ltS21_boxOk 12 ⟨4223, 4239, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_113 :
    ltS21_boxOk 12 ⟨4239, 4255, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_114 :
    ltS21_boxOk 12 ⟨4255, 4271, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_115 :
    ltS21_boxOk 12 ⟨4271, 4287, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_116 :
    ltS21_boxOk 12 ⟨4287, 4303, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_117 :
    ltS21_boxOk 12 ⟨4303, 4319, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_118 :
    ltS21_boxOk 12 ⟨4319, 4335, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_119 :
    ltS21_boxOk 12 ⟨4335, 4351, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_120 :
    ltS21_boxOk 12 ⟨4351, 4367, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_121 :
    ltS21_boxOk 12 ⟨4367, 4383, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_122 :
    ltS21_boxOk 12 ⟨4383, 4399, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_123 :
    ltS21_boxOk 12 ⟨4399, 4415, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_124 :
    ltS21_boxOk 12 ⟨4415, 4447, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_125 :
    ltS21_boxOk 12 ⟨4447, 4479, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_126 :
    ltS21_boxOk 12 ⟨4479, 4511, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_127 :
    ltS21_boxOk 12 ⟨4511, 4543, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_128 :
    ltS21_boxOk 12 ⟨4543, 4575, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_129 :
    ltS21_boxOk 12 ⟨4575, 4607, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_130 :
    ltS21_boxOk 12 ⟨4607, 4639, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_131 :
    ltS21_boxOk 12 ⟨4639, 4671, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_132 :
    ltS21_boxOk 12 ⟨4671, 4703, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_133 :
    ltS21_boxOk 12 ⟨4703, 4735, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_134 :
    ltS21_boxOk 12 ⟨4735, 4767, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_135 :
    ltS21_boxOk 12 ⟨4767, 4799, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_136 :
    ltS21_boxOk 12 ⟨4799, 4831, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_137 :
    ltS21_boxOk 12 ⟨4831, 4863, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_138 :
    ltS21_boxOk 12 ⟨4863, 4895, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_139 :
    ltS21_boxOk 12 ⟨4895, 4927, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_140 :
    ltS21_boxOk 12 ⟨4927, 4959, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_141 :
    ltS21_boxOk 12 ⟨4959, 4991, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_142 :
    ltS21_boxOk 12 ⟨4991, 5023, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_143 :
    ltS21_boxOk 12 ⟨5023, 5055, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_144 :
    ltS21_boxOk 12 ⟨5055, 5087, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_145 :
    ltS21_boxOk 12 ⟨5087, 5119, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_146 :
    ltS21_boxOk 12 ⟨5119, 5151, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_147 :
    ltS21_boxOk 12 ⟨5151, 5183, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_148 :
    ltS21_boxOk 12 ⟨5183, 5215, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_149 :
    ltS21_boxOk 12 ⟨5215, 5247, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_150 :
    ltS21_boxOk 12 ⟨5247, 5279, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_151 :
    ltS21_boxOk 12 ⟨5279, 5311, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_152 :
    ltS21_boxOk 12 ⟨5311, 5375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_153 :
    ltS21_boxOk 12 ⟨5375, 5439, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_154 :
    ltS21_boxOk 12 ⟨5439, 5503, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_155 :
    ltS21_boxOk 12 ⟨5503, 5567, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_156 :
    ltS21_boxOk 12 ⟨5567, 5631, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_157 :
    ltS21_boxOk 12 ⟨5631, 5695, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_158 :
    ltS21_boxOk 12 ⟨5695, 5759, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_159 :
    ltS21_boxOk 12 ⟨5759, 5823, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_160 :
    ltS21_boxOk 12 ⟨5823, 5887, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_161 :
    ltS21_boxOk 12 ⟨5887, 5951, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_162 :
    ltS21_boxOk 12 ⟨5951, 6015, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_163 :
    ltS21_boxOk 12 ⟨6015, 6079, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_164 :
    ltS21_boxOk 12 ⟨6079, 6143, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_165 :
    ltS21_boxOk 12 ⟨6143, 6207, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_166 :
    ltS21_boxOk 12 ⟨6207, 6271, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_167 :
    ltS21_boxOk 12 ⟨6271, 6335, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_168 :
    ltS21_boxOk 12 ⟨6335, 6399, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_169 :
    ltS21_boxOk 12 ⟨6399, 6463, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_170 :
    ltS21_boxOk 12 ⟨6463, 6527, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_171 :
    ltS21_boxOk 12 ⟨6527, 6591, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_172 :
    ltS21_boxOk 12 ⟨6591, 6655, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_173 :
    ltS21_boxOk 12 ⟨6655, 6719, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_174 :
    ltS21_boxOk 12 ⟨6719, 6783, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_175 :
    ltS21_boxOk 12 ⟨6783, 6911, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_176 :
    ltS21_boxOk 12 ⟨6911, 7039, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_177 :
    ltS21_boxOk 12 ⟨7039, 7167, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_178 :
    ltS21_boxOk 12 ⟨7167, 7295, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_179 :
    ltS21_boxOk 12 ⟨7295, 7423, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_180 :
    ltS21_boxOk 12 ⟨7423, 7551, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_181 :
    ltS21_boxOk 12 ⟨7551, 7679, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_182 :
    ltS21_boxOk 12 ⟨7679, 7807, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_183 :
    ltS21_boxOk 12 ⟨7807, 7935, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_184 :
    ltS21_boxOk 12 ⟨7935, 8063, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_185 :
    ltS21_boxOk 12 ⟨8063, 8191, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_186 :
    ltS21_boxOk 12 ⟨8191, 8319, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_187 :
    ltS21_boxOk 12 ⟨8319, 8447, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_188 :
    ltS21_boxOk 12 ⟨8447, 8575, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_189 :
    ltS21_boxOk 12 ⟨8575, 8703, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_190 :
    ltS21_boxOk 12 ⟨8703, 8831, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_191 :
    ltS21_boxOk 12 ⟨8831, 8959, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_192 :
    ltS21_boxOk 12 ⟨8959, 9087, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_193 :
    ltS21_boxOk 12 ⟨9087, 9215, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_194 :
    ltS21_boxOk 12 ⟨9215, 9343, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_195 :
    ltS21_boxOk 12 ⟨9343, 9471, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_196 :
    ltS21_boxOk 12 ⟨9471, 9727, 256, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_197 :
    ltS21_boxOk 12 ⟨9727, 9983, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_198 :
    ltS21_boxOk 12 ⟨9983, 10239, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_199 :
    ltS21_boxOk 12 ⟨10239, 10495, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_200 :
    ltS21_boxOk 12 ⟨10495, 10751, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_201 :
    ltS21_boxOk 12 ⟨10751, 11007, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_202 :
    ltS21_boxOk 12 ⟨11007, 11263, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_203 :
    ltS21_boxOk 12 ⟨11263, 11519, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_204 :
    ltS21_boxOk 12 ⟨11519, 11775, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_205 :
    ltS21_boxOk 12 ⟨11775, 12031, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_206 :
    ltS21_boxOk 12 ⟨12031, 12287, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_207 :
    ltS21_boxOk 12 ⟨12287, 12543, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_208 :
    ltS21_boxOk 12 ⟨12543, 12799, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_209 :
    ltS21_boxOk 12 ⟨12799, 13055, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_210 :
    ltS21_boxOk 12 ⟨13055, 13311, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_211 :
    ltS21_boxOk 12 ⟨13311, 13567, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_212 :
    ltS21_boxOk 12 ⟨13567, 13823, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_213 :
    ltS21_boxOk 12 ⟨13823, 14079, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_214 :
    ltS21_boxOk 12 ⟨14079, 14335, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_215 :
    ltS21_boxOk 12 ⟨14335, 14591, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_216 :
    ltS21_boxOk 12 ⟨14591, 15103, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_217 :
    ltS21_boxOk 12 ⟨15103, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      12 60 1
      3631 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      12 60 1
      13 1 (ltS21_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_59 <|
  hr
private theorem ltS21_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      12 60 1
      4351 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      12 60 1
      3631 256 (ltS21_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_119 <|
  hr
private theorem ltS21_sp12_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      12 60 1
      7423 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      12 60 1
      4351 256 (ltS21_sp12_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_179 <|
  hr
private theorem ltS21_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      12 60 1
      7423 256 ltS21_sp12_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp12_217 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS21_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      12 60 1
      13 1 ltS21_sp12_boxes = true :=
  ltS21_sp12_ok_s0 <|
  ltS21_sp12_ok_s1 <|
  ltS21_sp12_ok_s2 <|
  ltS21_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
