/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bCore

/-!
# Single Spin Chunk 2 for `[0.5028125, 0.5030] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS1rem2b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2b_sp6_0 :
    ltS1rem2b_boxOk 6 ⟨3584, 3585, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_1 :
    ltS1rem2b_boxOk 6 ⟨3585, 3587, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_2 :
    ltS1rem2b_boxOk 6 ⟨3587, 3591, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_3 :
    ltS1rem2b_boxOk 6 ⟨3591, 3599, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_4 :
    ltS1rem2b_boxOk 6 ⟨3599, 3607, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_5 :
    ltS1rem2b_boxOk 6 ⟨3607, 3623, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_6 :
    ltS1rem2b_boxOk 6 ⟨3623, 3639, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_7 :
    ltS1rem2b_boxOk 6 ⟨3639, 3655, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_8 :
    ltS1rem2b_boxOk 6 ⟨3655, 3671, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_9 :
    ltS1rem2b_boxOk 6 ⟨3671, 3687, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_10 :
    ltS1rem2b_boxOk 6 ⟨3687, 3703, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_11 :
    ltS1rem2b_boxOk 6 ⟨3703, 3719, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_12 :
    ltS1rem2b_boxOk 6 ⟨3719, 3735, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_13 :
    ltS1rem2b_boxOk 6 ⟨3735, 3751, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_14 :
    ltS1rem2b_boxOk 6 ⟨3751, 3767, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_15 :
    ltS1rem2b_boxOk 6 ⟨3767, 3783, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_16 :
    ltS1rem2b_boxOk 6 ⟨3783, 3799, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_17 :
    ltS1rem2b_boxOk 6 ⟨3799, 3815, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_18 :
    ltS1rem2b_boxOk 6 ⟨3815, 3831, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_19 :
    ltS1rem2b_boxOk 6 ⟨3831, 3847, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_20 :
    ltS1rem2b_boxOk 6 ⟨3847, 3863, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_21 :
    ltS1rem2b_boxOk 6 ⟨3863, 3879, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_22 :
    ltS1rem2b_boxOk 6 ⟨3879, 3895, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_23 :
    ltS1rem2b_boxOk 6 ⟨3895, 3911, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_24 :
    ltS1rem2b_boxOk 6 ⟨3911, 3927, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_25 :
    ltS1rem2b_boxOk 6 ⟨3927, 3943, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_26 :
    ltS1rem2b_boxOk 6 ⟨3943, 3959, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_27 :
    ltS1rem2b_boxOk 6 ⟨3959, 3975, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_28 :
    ltS1rem2b_boxOk 6 ⟨3975, 3991, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_29 :
    ltS1rem2b_boxOk 6 ⟨3991, 4007, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_30 :
    ltS1rem2b_boxOk 6 ⟨4007, 4023, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_31 :
    ltS1rem2b_boxOk 6 ⟨4023, 4039, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_32 :
    ltS1rem2b_boxOk 6 ⟨4039, 4055, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_33 :
    ltS1rem2b_boxOk 6 ⟨4055, 4071, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_34 :
    ltS1rem2b_boxOk 6 ⟨4071, 4087, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_35 :
    ltS1rem2b_boxOk 6 ⟨4087, 4103, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_36 :
    ltS1rem2b_boxOk 6 ⟨4103, 4119, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_37 :
    ltS1rem2b_boxOk 6 ⟨4119, 4135, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_38 :
    ltS1rem2b_boxOk 6 ⟨4135, 4151, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_39 :
    ltS1rem2b_boxOk 6 ⟨4151, 4167, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_40 :
    ltS1rem2b_boxOk 6 ⟨4167, 4183, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_41 :
    ltS1rem2b_boxOk 6 ⟨4183, 4199, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_42 :
    ltS1rem2b_boxOk 6 ⟨4199, 4215, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_43 :
    ltS1rem2b_boxOk 6 ⟨4215, 4231, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_44 :
    ltS1rem2b_boxOk 6 ⟨4231, 4247, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_45 :
    ltS1rem2b_boxOk 6 ⟨4247, 4263, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_46 :
    ltS1rem2b_boxOk 6 ⟨4263, 4279, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_47 :
    ltS1rem2b_boxOk 6 ⟨4279, 4295, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_48 :
    ltS1rem2b_boxOk 6 ⟨4295, 4311, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_49 :
    ltS1rem2b_boxOk 6 ⟨4311, 4327, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_50 :
    ltS1rem2b_boxOk 6 ⟨4327, 4343, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_51 :
    ltS1rem2b_boxOk 6 ⟨4343, 4359, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_52 :
    ltS1rem2b_boxOk 6 ⟨4359, 4375, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_53 :
    ltS1rem2b_boxOk 6 ⟨4375, 4407, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_54 :
    ltS1rem2b_boxOk 6 ⟨4407, 4439, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_55 :
    ltS1rem2b_boxOk 6 ⟨4439, 4471, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_56 :
    ltS1rem2b_boxOk 6 ⟨4471, 4503, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_57 :
    ltS1rem2b_boxOk 6 ⟨4503, 4535, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_58 :
    ltS1rem2b_boxOk 6 ⟨4535, 4567, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_59 :
    ltS1rem2b_boxOk 6 ⟨4567, 4599, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_60 :
    ltS1rem2b_boxOk 6 ⟨4599, 4631, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_61 :
    ltS1rem2b_boxOk 6 ⟨4631, 4663, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_62 :
    ltS1rem2b_boxOk 6 ⟨4663, 4695, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_63 :
    ltS1rem2b_boxOk 6 ⟨4695, 4727, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_64 :
    ltS1rem2b_boxOk 6 ⟨4727, 4759, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_65 :
    ltS1rem2b_boxOk 6 ⟨4759, 4791, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_66 :
    ltS1rem2b_boxOk 6 ⟨4791, 4823, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_67 :
    ltS1rem2b_boxOk 6 ⟨4823, 4855, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_68 :
    ltS1rem2b_boxOk 6 ⟨4855, 4919, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_69 :
    ltS1rem2b_boxOk 6 ⟨4919, 4983, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_70 :
    ltS1rem2b_boxOk 6 ⟨4983, 5047, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_71 :
    ltS1rem2b_boxOk 6 ⟨5047, 5111, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_72 :
    ltS1rem2b_boxOk 6 ⟨5111, 5175, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_73 :
    ltS1rem2b_boxOk 6 ⟨5175, 5239, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_74 :
    ltS1rem2b_boxOk 6 ⟨5239, 5303, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_75 :
    ltS1rem2b_boxOk 6 ⟨5303, 5367, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_76 :
    ltS1rem2b_boxOk 6 ⟨5367, 5431, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_77 :
    ltS1rem2b_boxOk 6 ⟨5431, 5495, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_78 :
    ltS1rem2b_boxOk 6 ⟨5495, 5559, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_79 :
    ltS1rem2b_boxOk 6 ⟨5559, 5623, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_80 :
    ltS1rem2b_boxOk 6 ⟨5623, 5687, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_81 :
    ltS1rem2b_boxOk 6 ⟨5687, 5751, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_82 :
    ltS1rem2b_boxOk 6 ⟨5751, 5815, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_83 :
    ltS1rem2b_boxOk 6 ⟨5815, 5879, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_84 :
    ltS1rem2b_boxOk 6 ⟨5879, 6007, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_85 :
    ltS1rem2b_boxOk 6 ⟨6007, 6135, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_86 :
    ltS1rem2b_boxOk 6 ⟨6135, 6263, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_87 :
    ltS1rem2b_boxOk 6 ⟨6263, 6391, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_88 :
    ltS1rem2b_boxOk 6 ⟨6391, 6519, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_89 :
    ltS1rem2b_boxOk 6 ⟨6519, 6647, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_90 :
    ltS1rem2b_boxOk 6 ⟨6647, 6775, 512, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_91 :
    ltS1rem2b_boxOk 6 ⟨6775, 6903, 512, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_92 :
    ltS1rem2b_boxOk 6 ⟨6903, 7031, 512, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_93 :
    ltS1rem2b_boxOk 6 ⟨7031, 7159, 512, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_94 :
    ltS1rem2b_boxOk 6 ⟨7159, 7287, 512, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_95 :
    ltS1rem2b_boxOk 6 ⟨7287, 7415, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_96 :
    ltS1rem2b_boxOk 6 ⟨7415, 7543, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_97 :
    ltS1rem2b_boxOk 6 ⟨7543, 7671, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_98 :
    ltS1rem2b_boxOk 6 ⟨7671, 7927, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_99 :
    ltS1rem2b_boxOk 6 ⟨7927, 8183, 512, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_100 :
    ltS1rem2b_boxOk 6 ⟨8183, 8439, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_101 :
    ltS1rem2b_boxOk 6 ⟨8439, 8695, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_102 :
    ltS1rem2b_boxOk 6 ⟨8695, 8951, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_103 :
    ltS1rem2b_boxOk 6 ⟨8951, 9207, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_104 :
    ltS1rem2b_boxOk 6 ⟨9207, 9463, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_105 :
    ltS1rem2b_boxOk 6 ⟨9463, 9719, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_106 :
    ltS1rem2b_boxOk 6 ⟨9719, 9975, 512, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_107 :
    ltS1rem2b_boxOk 6 ⟨9975, 10231, 512, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_108 :
    ltS1rem2b_boxOk 6 ⟨10231, 10487, 512, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_109 :
    ltS1rem2b_boxOk 6 ⟨10487, 10999, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_110 :
    ltS1rem2b_boxOk 6 ⟨10999, 11511, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_111 :
    ltS1rem2b_boxOk 6 ⟨11511, 12023, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_112 :
    ltS1rem2b_boxOk 6 ⟨12023, 12535, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_113 :
    ltS1rem2b_boxOk 6 ⟨12535, 13047, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_114 :
    ltS1rem2b_boxOk 6 ⟨13047, 13559, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_115 :
    ltS1rem2b_boxOk 6 ⟨13559, 14071, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_116 :
    ltS1rem2b_boxOk 6 ⟨14071, 14583, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_117 :
    ltS1rem2b_boxOk 6 ⟨14583, 15095, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_118 :
    ltS1rem2b_boxOk 6 ⟨15095, 15607, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_119 :
    ltS1rem2b_boxOk 6 ⟨15607, 16631, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_120 :
    ltS1rem2b_boxOk 6 ⟨16631, 17655, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_121 :
    ltS1rem2b_boxOk 6 ⟨17655, 18679, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_122 :
    ltS1rem2b_boxOk 6 ⟨18679, 19703, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_123 :
    ltS1rem2b_boxOk 6 ⟨19703, 20727, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_124 :
    ltS1rem2b_boxOk 6 ⟨20727, 21751, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_125 :
    ltS1rem2b_boxOk 6 ⟨21751, 22775, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_126 :
    ltS1rem2b_boxOk 6 ⟨22775, 23799, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_127 :
    ltS1rem2b_boxOk 6 ⟨23799, 24823, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_128 :
    ltS1rem2b_boxOk 6 ⟨24823, 26871, 512, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_129 :
    ltS1rem2b_boxOk 6 ⟨53742, 57591, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_130 :
    ltS1rem2b_boxOk 6 ⟨57591, 61440, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      6 60 1
      4599 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      6 60 1
      7 1 (ltS1rem2b_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_59 <|
  hr
private theorem ltS1rem2b_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      6 60 1
      16631 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      6 60 1
      4599 512 (ltS1rem2b_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_119 <|
  hr
private theorem ltS1rem2b_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      6 60 1
      16631 512 ltS1rem2b_sp6_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp6_130 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem2b_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      6 60 1
      7 1 ltS1rem2b_sp6_boxes = true :=
  ltS1rem2b_sp6_ok_s0 <|
  ltS1rem2b_sp6_ok_s1 <|
  ltS1rem2b_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
