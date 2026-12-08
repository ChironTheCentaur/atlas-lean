/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1bbCore

/-!
# Single-Correlator Spinning Continuum Chunk 0 for `[0.518225, 0.5184] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `top_1bb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1bb_sp2_0 :
    top_1bb_boxOk 2 ⟨3072, 3073, 1024, 29, 10, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_1 :
    top_1bb_boxOk 2 ⟨3073, 3075, 1024, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_2 :
    top_1bb_boxOk 2 ⟨3075, 3079, 1024, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_3 :
    top_1bb_boxOk 2 ⟨3079, 3087, 1024, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_4 :
    top_1bb_boxOk 2 ⟨3087, 3103, 1024, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_5 :
    top_1bb_boxOk 2 ⟨3103, 3135, 1024, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_6 :
    top_1bb_boxOk 2 ⟨3135, 3199, 1024, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_7 :
    top_1bb_boxOk 2 ⟨3199, 3263, 1024, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_8 :
    top_1bb_boxOk 2 ⟨3263, 3327, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_9 :
    top_1bb_boxOk 2 ⟨3327, 3391, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_10 :
    top_1bb_boxOk 2 ⟨3391, 3455, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_11 :
    top_1bb_boxOk 2 ⟨3455, 3519, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_12 :
    top_1bb_boxOk 2 ⟨3519, 3583, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_13 :
    top_1bb_boxOk 2 ⟨3583, 3647, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_14 :
    top_1bb_boxOk 2 ⟨3647, 3711, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_15 :
    top_1bb_boxOk 2 ⟨3711, 3775, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_16 :
    top_1bb_boxOk 2 ⟨3775, 3839, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_17 :
    top_1bb_boxOk 2 ⟨3839, 3903, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_18 :
    top_1bb_boxOk 2 ⟨3903, 3967, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_19 :
    top_1bb_boxOk 2 ⟨3967, 4031, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_20 :
    top_1bb_boxOk 2 ⟨4031, 4095, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_21 :
    top_1bb_boxOk 2 ⟨4095, 4159, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_22 :
    top_1bb_boxOk 2 ⟨4159, 4223, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_23 :
    top_1bb_boxOk 2 ⟨4223, 4287, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_24 :
    top_1bb_boxOk 2 ⟨4287, 4351, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_25 :
    top_1bb_boxOk 2 ⟨4351, 4415, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_26 :
    top_1bb_boxOk 2 ⟨4415, 4479, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_27 :
    top_1bb_boxOk 2 ⟨4479, 4543, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_28 :
    top_1bb_boxOk 2 ⟨4543, 4575, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_29 :
    top_1bb_boxOk 2 ⟨4575, 4607, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_30 :
    top_1bb_boxOk 2 ⟨4607, 4639, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_31 :
    top_1bb_boxOk 2 ⟨4639, 4671, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_32 :
    top_1bb_boxOk 2 ⟨4671, 4703, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_33 :
    top_1bb_boxOk 2 ⟨4703, 4735, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_34 :
    top_1bb_boxOk 2 ⟨4735, 4767, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_35 :
    top_1bb_boxOk 2 ⟨4767, 4799, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_36 :
    top_1bb_boxOk 2 ⟨4799, 4831, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_37 :
    top_1bb_boxOk 2 ⟨4831, 4863, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_38 :
    top_1bb_boxOk 2 ⟨4863, 4895, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_39 :
    top_1bb_boxOk 2 ⟨4895, 4911, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_40 :
    top_1bb_boxOk 2 ⟨4911, 4927, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_41 :
    top_1bb_boxOk 2 ⟨4927, 4943, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_42 :
    top_1bb_boxOk 2 ⟨4943, 4959, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_43 :
    top_1bb_boxOk 2 ⟨4959, 4975, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_44 :
    top_1bb_boxOk 2 ⟨4975, 4991, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_45 :
    top_1bb_boxOk 2 ⟨4991, 5007, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_46 :
    top_1bb_boxOk 2 ⟨5007, 5023, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_47 :
    top_1bb_boxOk 2 ⟨5023, 5039, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_48 :
    top_1bb_boxOk 2 ⟨5039, 5047, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_49 :
    top_1bb_boxOk 2 ⟨5047, 5055, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_50 :
    top_1bb_boxOk 2 ⟨5055, 5063, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_51 :
    top_1bb_boxOk 2 ⟨5063, 5071, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_52 :
    top_1bb_boxOk 2 ⟨5071, 5079, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_53 :
    top_1bb_boxOk 2 ⟨5079, 5087, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_54 :
    top_1bb_boxOk 2 ⟨5087, 5095, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_55 :
    top_1bb_boxOk 2 ⟨5095, 5103, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_56 :
    top_1bb_boxOk 2 ⟨5103, 5111, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_57 :
    top_1bb_boxOk 2 ⟨5111, 5119, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_58 :
    top_1bb_boxOk 2 ⟨5119, 5127, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_59 :
    top_1bb_boxOk 2 ⟨5127, 5135, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_60 :
    top_1bb_boxOk 2 ⟨5135, 5143, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_61 :
    top_1bb_boxOk 2 ⟨5143, 5151, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_62 :
    top_1bb_boxOk 2 ⟨5151, 5159, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_63 :
    top_1bb_boxOk 2 ⟨5159, 5167, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_64 :
    top_1bb_boxOk 2 ⟨5167, 5183, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_65 :
    top_1bb_boxOk 2 ⟨5183, 5199, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_66 :
    top_1bb_boxOk 2 ⟨5199, 5215, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_67 :
    top_1bb_boxOk 2 ⟨5215, 5231, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_68 :
    top_1bb_boxOk 2 ⟨5231, 5247, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_69 :
    top_1bb_boxOk 2 ⟨5247, 5263, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_70 :
    top_1bb_boxOk 2 ⟨5263, 5279, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_71 :
    top_1bb_boxOk 2 ⟨5279, 5295, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_72 :
    top_1bb_boxOk 2 ⟨5295, 5311, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_73 :
    top_1bb_boxOk 2 ⟨5311, 5343, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_74 :
    top_1bb_boxOk 2 ⟨5343, 5375, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_75 :
    top_1bb_boxOk 2 ⟨5375, 5407, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_76 :
    top_1bb_boxOk 2 ⟨5407, 5439, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_77 :
    top_1bb_boxOk 2 ⟨5439, 5471, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_78 :
    top_1bb_boxOk 2 ⟨5471, 5503, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_79 :
    top_1bb_boxOk 2 ⟨5503, 5535, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_80 :
    top_1bb_boxOk 2 ⟨5535, 5567, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_81 :
    top_1bb_boxOk 2 ⟨5567, 5599, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_82 :
    top_1bb_boxOk 2 ⟨5599, 5631, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_83 :
    top_1bb_boxOk 2 ⟨5631, 5663, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_84 :
    top_1bb_boxOk 2 ⟨5663, 5695, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_85 :
    top_1bb_boxOk 2 ⟨5695, 5727, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_86 :
    top_1bb_boxOk 2 ⟨5727, 5791, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_87 :
    top_1bb_boxOk 2 ⟨5791, 5855, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_88 :
    top_1bb_boxOk 2 ⟨5855, 5919, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_89 :
    top_1bb_boxOk 2 ⟨5919, 5983, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_90 :
    top_1bb_boxOk 2 ⟨5983, 6047, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_91 :
    top_1bb_boxOk 2 ⟨6047, 6111, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_92 :
    top_1bb_boxOk 2 ⟨6111, 6175, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_93 :
    top_1bb_boxOk 2 ⟨6175, 6239, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_94 :
    top_1bb_boxOk 2 ⟨6239, 6303, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_95 :
    top_1bb_boxOk 2 ⟨6303, 6367, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_96 :
    top_1bb_boxOk 2 ⟨6367, 6431, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_97 :
    top_1bb_boxOk 2 ⟨6431, 6495, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_98 :
    top_1bb_boxOk 2 ⟨6495, 6559, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_99 :
    top_1bb_boxOk 2 ⟨6559, 6623, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_100 :
    top_1bb_boxOk 2 ⟨6623, 6687, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_101 :
    top_1bb_boxOk 2 ⟨6687, 6751, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_102 :
    top_1bb_boxOk 2 ⟨6751, 6815, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_103 :
    top_1bb_boxOk 2 ⟨6815, 6879, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_104 :
    top_1bb_boxOk 2 ⟨6879, 6943, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_105 :
    top_1bb_boxOk 2 ⟨6943, 7007, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_106 :
    top_1bb_boxOk 2 ⟨7007, 7071, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_107 :
    top_1bb_boxOk 2 ⟨7071, 7135, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_108 :
    top_1bb_boxOk 2 ⟨7135, 7199, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_109 :
    top_1bb_boxOk 2 ⟨7199, 7263, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_110 :
    top_1bb_boxOk 2 ⟨7263, 7327, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_111 :
    top_1bb_boxOk 2 ⟨7327, 7391, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_112 :
    top_1bb_boxOk 2 ⟨7391, 7519, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_113 :
    top_1bb_boxOk 2 ⟨7519, 7647, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_114 :
    top_1bb_boxOk 2 ⟨7647, 7775, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_115 :
    top_1bb_boxOk 2 ⟨7775, 7903, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_116 :
    top_1bb_boxOk 2 ⟨7903, 8031, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_117 :
    top_1bb_boxOk 2 ⟨8031, 8159, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_118 :
    top_1bb_boxOk 2 ⟨8159, 8287, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_119 :
    top_1bb_boxOk 2 ⟨8287, 8415, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_120 :
    top_1bb_boxOk 2 ⟨8415, 8543, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_121 :
    top_1bb_boxOk 2 ⟨8543, 8671, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_122 :
    top_1bb_boxOk 2 ⟨8671, 8799, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_123 :
    top_1bb_boxOk 2 ⟨8799, 8927, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_124 :
    top_1bb_boxOk 2 ⟨8927, 9055, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_125 :
    top_1bb_boxOk 2 ⟨9055, 9183, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_126 :
    top_1bb_boxOk 2 ⟨9183, 9311, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_127 :
    top_1bb_boxOk 2 ⟨9311, 9439, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_128 :
    top_1bb_boxOk 2 ⟨9439, 9567, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_129 :
    top_1bb_boxOk 2 ⟨9567, 9695, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_130 :
    top_1bb_boxOk 2 ⟨9695, 9823, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_131 :
    top_1bb_boxOk 2 ⟨9823, 9951, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_132 :
    top_1bb_boxOk 2 ⟨9951, 10079, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_133 :
    top_1bb_boxOk 2 ⟨10079, 10207, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_134 :
    top_1bb_boxOk 2 ⟨10207, 10335, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_135 :
    top_1bb_boxOk 2 ⟨10335, 10463, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_136 :
    top_1bb_boxOk 2 ⟨10463, 10591, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_137 :
    top_1bb_boxOk 2 ⟨10591, 10719, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_138 :
    top_1bb_boxOk 2 ⟨10719, 10975, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_139 :
    top_1bb_boxOk 2 ⟨10975, 11231, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_140 :
    top_1bb_boxOk 2 ⟨11231, 11487, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_141 :
    top_1bb_boxOk 2 ⟨11487, 11743, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_142 :
    top_1bb_boxOk 2 ⟨11743, 11999, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_143 :
    top_1bb_boxOk 2 ⟨11999, 12255, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_144 :
    top_1bb_boxOk 2 ⟨12255, 12511, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_145 :
    top_1bb_boxOk 2 ⟨12511, 12767, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_146 :
    top_1bb_boxOk 2 ⟨12767, 13023, 1024, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_147 :
    top_1bb_boxOk 2 ⟨13023, 13279, 1024, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_148 :
    top_1bb_boxOk 2 ⟨13279, 13535, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_149 :
    top_1bb_boxOk 2 ⟨13535, 13791, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_150 :
    top_1bb_boxOk 2 ⟨13791, 14047, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_151 :
    top_1bb_boxOk 2 ⟨14047, 14303, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_152 :
    top_1bb_boxOk 2 ⟨14303, 14559, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_153 :
    top_1bb_boxOk 2 ⟨14559, 14815, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_154 :
    top_1bb_boxOk 2 ⟨14815, 15071, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_155 :
    top_1bb_boxOk 2 ⟨15071, 15583, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_156 :
    top_1bb_boxOk 2 ⟨15583, 16095, 1024, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_157 :
    top_1bb_boxOk 2 ⟨16095, 16607, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_158 :
    top_1bb_boxOk 2 ⟨16607, 17119, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_159 :
    top_1bb_boxOk 2 ⟨17119, 17631, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_160 :
    top_1bb_boxOk 2 ⟨17631, 18143, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_161 :
    top_1bb_boxOk 2 ⟨18143, 18655, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_162 :
    top_1bb_boxOk 2 ⟨18655, 19167, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_163 :
    top_1bb_boxOk 2 ⟨19167, 19679, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_164 :
    top_1bb_boxOk 2 ⟨19679, 20191, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_165 :
    top_1bb_boxOk 2 ⟨20191, 20703, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_166 :
    top_1bb_boxOk 2 ⟨20703, 21215, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_167 :
    top_1bb_boxOk 2 ⟨21215, 21727, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_168 :
    top_1bb_boxOk 2 ⟨21727, 22239, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_169 :
    top_1bb_boxOk 2 ⟨22239, 22751, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_170 :
    top_1bb_boxOk 2 ⟨22751, 23775, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_171 :
    top_1bb_boxOk 2 ⟨23775, 24799, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_172 :
    top_1bb_boxOk 2 ⟨24799, 25823, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_173 :
    top_1bb_boxOk 2 ⟨25823, 26847, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_174 :
    top_1bb_boxOk 2 ⟨26847, 27871, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_175 :
    top_1bb_boxOk 2 ⟨27871, 28895, 1024, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_176 :
    top_1bb_boxOk 2 ⟨28895, 29919, 1024, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_177 :
    top_1bb_boxOk 2 ⟨29919, 30943, 1024, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_178 :
    top_1bb_boxOk 2 ⟨30943, 31967, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_179 :
    top_1bb_boxOk 2 ⟨31967, 32991, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_180 :
    top_1bb_boxOk 2 ⟨32991, 34015, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_181 :
    top_1bb_boxOk 2 ⟨34015, 35039, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_182 :
    top_1bb_boxOk 2 ⟨35039, 36063, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_183 :
    top_1bb_boxOk 2 ⟨36063, 38111, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_184 :
    top_1bb_boxOk 2 ⟨38111, 40159, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_185 :
    top_1bb_boxOk 2 ⟨40159, 42207, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_186 :
    top_1bb_boxOk 2 ⟨42207, 44255, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_187 :
    top_1bb_boxOk 2 ⟨44255, 46303, 1024, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_188 :
    top_1bb_boxOk 2 ⟨46303, 48351, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_189 :
    top_1bb_boxOk 2 ⟨48351, 50399, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_190 :
    top_1bb_boxOk 2 ⟨50399, 52447, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_191 :
    top_1bb_boxOk 2 ⟨52447, 54495, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_192 :
    top_1bb_boxOk 2 ⟨54495, 56543, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_193 :
    top_1bb_boxOk 2 ⟨56543, 58591, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_194 :
    top_1bb_boxOk 2 ⟨58591, 61440, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      2 60 1
      5135 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      2 60 1
      3 1 (top_1bb_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_59 <|
  hr
private theorem top_1bb_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      2 60 1
      8415 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      2 60 1
      5135 1024 (top_1bb_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_119 <|
  hr
private theorem top_1bb_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      2 60 1
      32991 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      2 60 1
      8415 1024 (top_1bb_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_179 <|
  hr
private theorem top_1bb_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      2 60 1
      32991 1024 top_1bb_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp2_194 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_1bb_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      2 60 1
      3 1 top_1bb_sp2_boxes = true :=
  top_1bb_sp2_ok_s0 <|
  top_1bb_sp2_ok_s1 <|
  top_1bb_sp2_ok_s2 <|
  top_1bb_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
