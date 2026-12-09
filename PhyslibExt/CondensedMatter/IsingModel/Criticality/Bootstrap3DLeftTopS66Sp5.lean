/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS66Core

/-!
# Single Spin Chunk 5 for `[0.51680, 0.51700] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS66` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS66_sp12_0 :
    ltS66_boxOk 12 ⟨3328, 3329, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_1 :
    ltS66_boxOk 12 ⟨3329, 3330, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_2 :
    ltS66_boxOk 12 ⟨3330, 3331, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_3 :
    ltS66_boxOk 12 ⟨3331, 3333, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_4 :
    ltS66_boxOk 12 ⟨3333, 3335, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_5 :
    ltS66_boxOk 12 ⟨3335, 3337, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_6 :
    ltS66_boxOk 12 ⟨3337, 3339, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_7 :
    ltS66_boxOk 12 ⟨3339, 3341, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_8 :
    ltS66_boxOk 12 ⟨3341, 3343, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_9 :
    ltS66_boxOk 12 ⟨3343, 3345, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_10 :
    ltS66_boxOk 12 ⟨3345, 3347, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_11 :
    ltS66_boxOk 12 ⟨3347, 3351, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_12 :
    ltS66_boxOk 12 ⟨3351, 3355, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_13 :
    ltS66_boxOk 12 ⟨3355, 3359, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_14 :
    ltS66_boxOk 12 ⟨3359, 3363, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_15 :
    ltS66_boxOk 12 ⟨3363, 3367, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_16 :
    ltS66_boxOk 12 ⟨3367, 3371, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_17 :
    ltS66_boxOk 12 ⟨3371, 3375, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_18 :
    ltS66_boxOk 12 ⟨3375, 3379, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_19 :
    ltS66_boxOk 12 ⟨3379, 3383, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_20 :
    ltS66_boxOk 12 ⟨3383, 3387, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_21 :
    ltS66_boxOk 12 ⟨3387, 3391, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_22 :
    ltS66_boxOk 12 ⟨3391, 3395, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_23 :
    ltS66_boxOk 12 ⟨3395, 3399, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_24 :
    ltS66_boxOk 12 ⟨3399, 3403, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_25 :
    ltS66_boxOk 12 ⟨3403, 3407, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_26 :
    ltS66_boxOk 12 ⟨3407, 3411, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_27 :
    ltS66_boxOk 12 ⟨3411, 3415, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_28 :
    ltS66_boxOk 12 ⟨3415, 3419, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_29 :
    ltS66_boxOk 12 ⟨3419, 3423, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_30 :
    ltS66_boxOk 12 ⟨3423, 3427, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_31 :
    ltS66_boxOk 12 ⟨3427, 3435, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_32 :
    ltS66_boxOk 12 ⟨3435, 3443, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_33 :
    ltS66_boxOk 12 ⟨3443, 3451, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_34 :
    ltS66_boxOk 12 ⟨3451, 3459, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_35 :
    ltS66_boxOk 12 ⟨3459, 3467, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_36 :
    ltS66_boxOk 12 ⟨3467, 3475, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_37 :
    ltS66_boxOk 12 ⟨3475, 3483, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_38 :
    ltS66_boxOk 12 ⟨3483, 3491, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_39 :
    ltS66_boxOk 12 ⟨3491, 3499, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_40 :
    ltS66_boxOk 12 ⟨3499, 3507, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_41 :
    ltS66_boxOk 12 ⟨3507, 3515, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_42 :
    ltS66_boxOk 12 ⟨3515, 3523, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_43 :
    ltS66_boxOk 12 ⟨3523, 3531, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_44 :
    ltS66_boxOk 12 ⟨3531, 3539, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_45 :
    ltS66_boxOk 12 ⟨3539, 3547, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_46 :
    ltS66_boxOk 12 ⟨3547, 3555, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_47 :
    ltS66_boxOk 12 ⟨3555, 3563, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_48 :
    ltS66_boxOk 12 ⟨3563, 3571, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_49 :
    ltS66_boxOk 12 ⟨3571, 3579, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_50 :
    ltS66_boxOk 12 ⟨3579, 3587, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_51 :
    ltS66_boxOk 12 ⟨3587, 3595, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_52 :
    ltS66_boxOk 12 ⟨3595, 3603, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_53 :
    ltS66_boxOk 12 ⟨3603, 3611, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_54 :
    ltS66_boxOk 12 ⟨3611, 3619, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_55 :
    ltS66_boxOk 12 ⟨3619, 3627, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_56 :
    ltS66_boxOk 12 ⟨3627, 3635, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_57 :
    ltS66_boxOk 12 ⟨3635, 3651, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_58 :
    ltS66_boxOk 12 ⟨3651, 3667, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_59 :
    ltS66_boxOk 12 ⟨3667, 3683, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_60 :
    ltS66_boxOk 12 ⟨3683, 3699, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_61 :
    ltS66_boxOk 12 ⟨3699, 3715, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_62 :
    ltS66_boxOk 12 ⟨3715, 3731, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_63 :
    ltS66_boxOk 12 ⟨3731, 3747, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_64 :
    ltS66_boxOk 12 ⟨3747, 3763, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_65 :
    ltS66_boxOk 12 ⟨3763, 3779, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_66 :
    ltS66_boxOk 12 ⟨3779, 3795, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_67 :
    ltS66_boxOk 12 ⟨3795, 3811, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_68 :
    ltS66_boxOk 12 ⟨3811, 3827, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_69 :
    ltS66_boxOk 12 ⟨3827, 3843, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_70 :
    ltS66_boxOk 12 ⟨3843, 3859, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_71 :
    ltS66_boxOk 12 ⟨3859, 3875, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_72 :
    ltS66_boxOk 12 ⟨3875, 3891, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_73 :
    ltS66_boxOk 12 ⟨3891, 3907, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_74 :
    ltS66_boxOk 12 ⟨3907, 3923, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_75 :
    ltS66_boxOk 12 ⟨3923, 3939, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_76 :
    ltS66_boxOk 12 ⟨3939, 3955, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_77 :
    ltS66_boxOk 12 ⟨3955, 3987, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_78 :
    ltS66_boxOk 12 ⟨3987, 4019, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_79 :
    ltS66_boxOk 12 ⟨4019, 4051, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_80 :
    ltS66_boxOk 12 ⟨4051, 4083, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_81 :
    ltS66_boxOk 12 ⟨4083, 4115, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_82 :
    ltS66_boxOk 12 ⟨4115, 4147, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_83 :
    ltS66_boxOk 12 ⟨4147, 4179, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_84 :
    ltS66_boxOk 12 ⟨4179, 4211, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_85 :
    ltS66_boxOk 12 ⟨4211, 4243, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_86 :
    ltS66_boxOk 12 ⟨4243, 4275, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_87 :
    ltS66_boxOk 12 ⟨4275, 4307, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_88 :
    ltS66_boxOk 12 ⟨4307, 4339, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_89 :
    ltS66_boxOk 12 ⟨4339, 4371, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_90 :
    ltS66_boxOk 12 ⟨4371, 4403, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_91 :
    ltS66_boxOk 12 ⟨4403, 4435, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_92 :
    ltS66_boxOk 12 ⟨4435, 4467, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_93 :
    ltS66_boxOk 12 ⟨4467, 4531, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_94 :
    ltS66_boxOk 12 ⟨4531, 4595, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_95 :
    ltS66_boxOk 12 ⟨4595, 4659, 256, 22, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_96 :
    ltS66_boxOk 12 ⟨4659, 4723, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_97 :
    ltS66_boxOk 12 ⟨4723, 4787, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_98 :
    ltS66_boxOk 12 ⟨4787, 4851, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_99 :
    ltS66_boxOk 12 ⟨4851, 4915, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_100 :
    ltS66_boxOk 12 ⟨4915, 4979, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_101 :
    ltS66_boxOk 12 ⟨4979, 5043, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_102 :
    ltS66_boxOk 12 ⟨5043, 5107, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_103 :
    ltS66_boxOk 12 ⟨5107, 5171, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_104 :
    ltS66_boxOk 12 ⟨5171, 5235, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_105 :
    ltS66_boxOk 12 ⟨5235, 5299, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_106 :
    ltS66_boxOk 12 ⟨5299, 5363, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_107 :
    ltS66_boxOk 12 ⟨5363, 5491, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_108 :
    ltS66_boxOk 12 ⟨5491, 5619, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_109 :
    ltS66_boxOk 12 ⟨5619, 5747, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_110 :
    ltS66_boxOk 12 ⟨5747, 5875, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_111 :
    ltS66_boxOk 12 ⟨5875, 6003, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_112 :
    ltS66_boxOk 12 ⟨6003, 6131, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_113 :
    ltS66_boxOk 12 ⟨6131, 6259, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_114 :
    ltS66_boxOk 12 ⟨6259, 6387, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_115 :
    ltS66_boxOk 12 ⟨6387, 6515, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_116 :
    ltS66_boxOk 12 ⟨6515, 6643, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_117 :
    ltS66_boxOk 12 ⟨6643, 6771, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_118 :
    ltS66_boxOk 12 ⟨6771, 6899, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_119 :
    ltS66_boxOk 12 ⟨6899, 7027, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_120 :
    ltS66_boxOk 12 ⟨7027, 7155, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_121 :
    ltS66_boxOk 12 ⟨7155, 7411, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_122 :
    ltS66_boxOk 12 ⟨7411, 7667, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_123 :
    ltS66_boxOk 12 ⟨7667, 7923, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_124 :
    ltS66_boxOk 12 ⟨7923, 8179, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_125 :
    ltS66_boxOk 12 ⟨8179, 8435, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_126 :
    ltS66_boxOk 12 ⟨8435, 8691, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_127 :
    ltS66_boxOk 12 ⟨8691, 8947, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_128 :
    ltS66_boxOk 12 ⟨8947, 9203, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_129 :
    ltS66_boxOk 12 ⟨9203, 9459, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_130 :
    ltS66_boxOk 12 ⟨9459, 9715, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_131 :
    ltS66_boxOk 12 ⟨9715, 9971, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_132 :
    ltS66_boxOk 12 ⟨9971, 10227, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_133 :
    ltS66_boxOk 12 ⟨10227, 10483, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_134 :
    ltS66_boxOk 12 ⟨10483, 10995, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_135 :
    ltS66_boxOk 12 ⟨10995, 11507, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_136 :
    ltS66_boxOk 12 ⟨11507, 12019, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_137 :
    ltS66_boxOk 12 ⟨12019, 12531, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_138 :
    ltS66_boxOk 12 ⟨12531, 13043, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_139 :
    ltS66_boxOk 12 ⟨13043, 13555, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_140 :
    ltS66_boxOk 12 ⟨13555, 14067, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_141 :
    ltS66_boxOk 12 ⟨14067, 14579, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_142 :
    ltS66_boxOk 12 ⟨14579, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp12_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      12 60 1
      3683 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      12 60 1
      13 1 (ltS66_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_59 <|
  hr
private theorem ltS66_sp12_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      12 60 1
      7027 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      12 60 1
      3683 256 (ltS66_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_119 <|
  hr
private theorem ltS66_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      12 60 1
      7027 256 ltS66_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp12_142 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS66_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      12 60 1
      13 1 ltS66_sp12_boxes = true :=
  ltS66_sp12_ok_s0 <|
  ltS66_sp12_ok_s1 <|
  ltS66_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
