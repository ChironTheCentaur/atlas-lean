/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbCore

/-!
# Mixed Odd Chunk 4 for `[0.518225,0.5184]x[1.39625,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6q1_03bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bbb_od4_0 :
    b6q1_03bbb_odBoxOk 4
      ⟨320, 321, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_1 :
    b6q1_03bbb_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_2 :
    b6q1_03bbb_odBoxOk 4
      ⟨323, 327, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_3 :
    b6q1_03bbb_odBoxOk 4
      ⟨327, 331, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_4 :
    b6q1_03bbb_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_5 :
    b6q1_03bbb_odBoxOk 4
      ⟨339, 347, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_6 :
    b6q1_03bbb_odBoxOk 4
      ⟨347, 351, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_7 :
    b6q1_03bbb_odBoxOk 4
      ⟨351, 355, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_8 :
    b6q1_03bbb_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_9 :
    b6q1_03bbb_odBoxOk 4
      ⟨359, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_10 :
    b6q1_03bbb_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_11 :
    b6q1_03bbb_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_12 :
    b6q1_03bbb_odBoxOk 4
      ⟨371, 375, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_13 :
    b6q1_03bbb_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_14 :
    b6q1_03bbb_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_15 :
    b6q1_03bbb_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_16 :
    b6q1_03bbb_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_17 :
    b6q1_03bbb_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_18 :
    b6q1_03bbb_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_19 :
    b6q1_03bbb_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_20 :
    b6q1_03bbb_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_21 :
    b6q1_03bbb_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_22 :
    b6q1_03bbb_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_23 :
    b6q1_03bbb_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_24 :
    b6q1_03bbb_odBoxOk 4
      ⟨782, 783, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_25 :
    b6q1_03bbb_odBoxOk 4
      ⟨1566, 1567, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_26 :
    b6q1_03bbb_odBoxOk 4
      ⟨1567, 1568, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_27 :
    b6q1_03bbb_odBoxOk 4
      ⟨1568, 1569, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_28 :
    b6q1_03bbb_odBoxOk 4
      ⟨3138, 3139, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_29 :
    b6q1_03bbb_odBoxOk 4
      ⟨3139, 3140, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_30 :
    b6q1_03bbb_odBoxOk 4
      ⟨3140, 3141, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_31 :
    b6q1_03bbb_odBoxOk 4
      ⟨3141, 3142, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_32 :
    b6q1_03bbb_odBoxOk 4
      ⟨3142, 3143, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_33 :
    b6q1_03bbb_odBoxOk 4
      ⟨3143, 3145, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_34 :
    b6q1_03bbb_odBoxOk 4
      ⟨3145, 3147, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_35 :
    b6q1_03bbb_odBoxOk 4
      ⟨3147, 3151, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_36 :
    b6q1_03bbb_odBoxOk 4
      ⟨3151, 3155, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_37 :
    b6q1_03bbb_odBoxOk 4
      ⟨3155, 3159, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_38 :
    b6q1_03bbb_odBoxOk 4
      ⟨3159, 3167, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_39 :
    b6q1_03bbb_odBoxOk 4
      ⟨3167, 3175, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_40 :
    b6q1_03bbb_odBoxOk 4
      ⟨3175, 3183, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_41 :
    b6q1_03bbb_odBoxOk 4
      ⟨3183, 3199, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_42 :
    b6q1_03bbb_odBoxOk 4
      ⟨3199, 3215, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_43 :
    b6q1_03bbb_odBoxOk 4
      ⟨3215, 3231, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_44 :
    b6q1_03bbb_odBoxOk 4
      ⟨3231, 3247, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_45 :
    b6q1_03bbb_odBoxOk 4
      ⟨3247, 3263, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_46 :
    b6q1_03bbb_odBoxOk 4
      ⟨3263, 3295, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_47 :
    b6q1_03bbb_odBoxOk 4
      ⟨3295, 3327, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_48 :
    b6q1_03bbb_odBoxOk 4
      ⟨3327, 3359, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_49 :
    b6q1_03bbb_odBoxOk 4
      ⟨3359, 3391, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_50 :
    b6q1_03bbb_odBoxOk 4
      ⟨3391, 3423, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_51 :
    b6q1_03bbb_odBoxOk 4
      ⟨3423, 3455, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_52 :
    b6q1_03bbb_odBoxOk 4
      ⟨3455, 3487, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_53 :
    b6q1_03bbb_odBoxOk 4
      ⟨3487, 3519, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_54 :
    b6q1_03bbb_odBoxOk 4
      ⟨3519, 3583, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_55 :
    b6q1_03bbb_odBoxOk 4
      ⟨3583, 3647, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_56 :
    b6q1_03bbb_odBoxOk 4
      ⟨3647, 3711, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_57 :
    b6q1_03bbb_odBoxOk 4
      ⟨3711, 3775, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_58 :
    b6q1_03bbb_odBoxOk 4
      ⟨3775, 3839, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_59 :
    b6q1_03bbb_odBoxOk 4
      ⟨3839, 3903, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_60 :
    b6q1_03bbb_odBoxOk 4
      ⟨3903, 3967, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_61 :
    b6q1_03bbb_odBoxOk 4
      ⟨3967, 4031, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_62 :
    b6q1_03bbb_odBoxOk 4
      ⟨4031, 4095, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_63 :
    b6q1_03bbb_odBoxOk 4
      ⟨4095, 4159, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_64 :
    b6q1_03bbb_odBoxOk 4
      ⟨4159, 4223, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_65 :
    b6q1_03bbb_odBoxOk 4
      ⟨4223, 4287, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_66 :
    b6q1_03bbb_odBoxOk 4
      ⟨4287, 4351, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_67 :
    b6q1_03bbb_odBoxOk 4
      ⟨4351, 4415, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_68 :
    b6q1_03bbb_odBoxOk 4
      ⟨4415, 4479, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_69 :
    b6q1_03bbb_odBoxOk 4
      ⟨4479, 4543, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_70 :
    b6q1_03bbb_odBoxOk 4
      ⟨4543, 4607, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_71 :
    b6q1_03bbb_odBoxOk 4
      ⟨4607, 4671, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_72 :
    b6q1_03bbb_odBoxOk 4
      ⟨4671, 4735, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_73 :
    b6q1_03bbb_odBoxOk 4
      ⟨4735, 4799, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_74 :
    b6q1_03bbb_odBoxOk 4
      ⟨4799, 4863, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_75 :
    b6q1_03bbb_odBoxOk 4
      ⟨4863, 4927, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_76 :
    b6q1_03bbb_odBoxOk 4
      ⟨4927, 4991, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_77 :
    b6q1_03bbb_odBoxOk 4
      ⟨4991, 5055, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_78 :
    b6q1_03bbb_odBoxOk 4
      ⟨5055, 5119, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_79 :
    b6q1_03bbb_odBoxOk 4
      ⟨5119, 5151, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_80 :
    b6q1_03bbb_odBoxOk 4
      ⟨5151, 5183, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_81 :
    b6q1_03bbb_odBoxOk 4
      ⟨5183, 5215, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_82 :
    b6q1_03bbb_odBoxOk 4
      ⟨5215, 5247, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_83 :
    b6q1_03bbb_odBoxOk 4
      ⟨5247, 5279, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_84 :
    b6q1_03bbb_odBoxOk 4
      ⟨5279, 5311, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_85 :
    b6q1_03bbb_odBoxOk 4
      ⟨5311, 5343, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_86 :
    b6q1_03bbb_odBoxOk 4
      ⟨5343, 5375, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_87 :
    b6q1_03bbb_odBoxOk 4
      ⟨5375, 5407, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_88 :
    b6q1_03bbb_odBoxOk 4
      ⟨5407, 5439, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_89 :
    b6q1_03bbb_odBoxOk 4
      ⟨5439, 5471, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_90 :
    b6q1_03bbb_odBoxOk 4
      ⟨5471, 5487, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_91 :
    b6q1_03bbb_odBoxOk 4
      ⟨5487, 5503, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_92 :
    b6q1_03bbb_odBoxOk 4
      ⟨5503, 5519, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_93 :
    b6q1_03bbb_odBoxOk 4
      ⟨5519, 5535, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_94 :
    b6q1_03bbb_odBoxOk 4
      ⟨5535, 5551, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_95 :
    b6q1_03bbb_odBoxOk 4
      ⟨5551, 5567, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_96 :
    b6q1_03bbb_odBoxOk 4
      ⟨5567, 5583, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_97 :
    b6q1_03bbb_odBoxOk 4
      ⟨5583, 5599, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_98 :
    b6q1_03bbb_odBoxOk 4
      ⟨5599, 5615, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_99 :
    b6q1_03bbb_odBoxOk 4
      ⟨5615, 5631, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_100 :
    b6q1_03bbb_odBoxOk 4
      ⟨5631, 5647, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_101 :
    b6q1_03bbb_odBoxOk 4
      ⟨5647, 5663, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_102 :
    b6q1_03bbb_odBoxOk 4
      ⟨5663, 5679, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_103 :
    b6q1_03bbb_odBoxOk 4
      ⟨5679, 5695, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_104 :
    b6q1_03bbb_odBoxOk 4
      ⟨5695, 5711, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_105 :
    b6q1_03bbb_odBoxOk 4
      ⟨5711, 5727, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_106 :
    b6q1_03bbb_odBoxOk 4
      ⟨5727, 5759, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_107 :
    b6q1_03bbb_odBoxOk 4
      ⟨5759, 5791, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_108 :
    b6q1_03bbb_odBoxOk 4
      ⟨5791, 5823, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_109 :
    b6q1_03bbb_odBoxOk 4
      ⟨5823, 5855, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_110 :
    b6q1_03bbb_odBoxOk 4
      ⟨5855, 5887, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_111 :
    b6q1_03bbb_odBoxOk 4
      ⟨5887, 5919, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_112 :
    b6q1_03bbb_odBoxOk 4
      ⟨5919, 5951, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_113 :
    b6q1_03bbb_odBoxOk 4
      ⟨5951, 5983, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_114 :
    b6q1_03bbb_odBoxOk 4
      ⟨5983, 6015, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_115 :
    b6q1_03bbb_odBoxOk 4
      ⟨6015, 6079, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_116 :
    b6q1_03bbb_odBoxOk 4
      ⟨6079, 6143, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_117 :
    b6q1_03bbb_odBoxOk 4
      ⟨6143, 6207, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_118 :
    b6q1_03bbb_odBoxOk 4
      ⟨6207, 6271, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_119 :
    b6q1_03bbb_odBoxOk 4
      ⟨6271, 6335, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_120 :
    b6q1_03bbb_odBoxOk 4
      ⟨6335, 6399, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_121 :
    b6q1_03bbb_odBoxOk 4
      ⟨6399, 6463, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_122 :
    b6q1_03bbb_odBoxOk 4
      ⟨6463, 6527, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_123 :
    b6q1_03bbb_odBoxOk 4
      ⟨6527, 6591, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_124 :
    b6q1_03bbb_odBoxOk 4
      ⟨6591, 6655, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_125 :
    b6q1_03bbb_odBoxOk 4
      ⟨6655, 6783, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_126 :
    b6q1_03bbb_odBoxOk 4
      ⟨6783, 6911, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_127 :
    b6q1_03bbb_odBoxOk 4
      ⟨6911, 7039, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_128 :
    b6q1_03bbb_odBoxOk 4
      ⟨7039, 7167, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_129 :
    b6q1_03bbb_odBoxOk 4
      ⟨7167, 7295, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_130 :
    b6q1_03bbb_odBoxOk 4
      ⟨7295, 7423, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_131 :
    b6q1_03bbb_odBoxOk 4
      ⟨7423, 7551, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_132 :
    b6q1_03bbb_odBoxOk 4
      ⟨7551, 7679, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_133 :
    b6q1_03bbb_odBoxOk 4
      ⟨7679, 7807, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_134 :
    b6q1_03bbb_odBoxOk 4
      ⟨7807, 7935, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_135 :
    b6q1_03bbb_odBoxOk 4
      ⟨7935, 8063, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_136 :
    b6q1_03bbb_odBoxOk 4
      ⟨8063, 8191, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_137 :
    b6q1_03bbb_odBoxOk 4
      ⟨8191, 8447, 512, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_138 :
    b6q1_03bbb_odBoxOk 4
      ⟨8447, 8703, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_139 :
    b6q1_03bbb_odBoxOk 4
      ⟨8703, 8959, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_140 :
    b6q1_03bbb_odBoxOk 4
      ⟨8959, 9215, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_141 :
    b6q1_03bbb_odBoxOk 4
      ⟨9215, 9471, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_142 :
    b6q1_03bbb_odBoxOk 4
      ⟨9471, 9727, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_143 :
    b6q1_03bbb_odBoxOk 4
      ⟨9727, 9983, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_144 :
    b6q1_03bbb_odBoxOk 4
      ⟨9983, 10239, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_145 :
    b6q1_03bbb_odBoxOk 4
      ⟨10239, 10495, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_146 :
    b6q1_03bbb_odBoxOk 4
      ⟨10495, 10751, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_147 :
    b6q1_03bbb_odBoxOk 4
      ⟨10751, 11007, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_148 :
    b6q1_03bbb_odBoxOk 4
      ⟨11007, 11263, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_149 :
    b6q1_03bbb_odBoxOk 4
      ⟨11263, 11519, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_150 :
    b6q1_03bbb_odBoxOk 4
      ⟨11519, 11775, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_151 :
    b6q1_03bbb_odBoxOk 4
      ⟨11775, 12287, 512, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_152 :
    b6q1_03bbb_odBoxOk 4
      ⟨12287, 12799, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_153 :
    b6q1_03bbb_odBoxOk 4
      ⟨12799, 13311, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_154 :
    b6q1_03bbb_odBoxOk 4
      ⟨13311, 13823, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_155 :
    b6q1_03bbb_odBoxOk 4
      ⟨13823, 14335, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_156 :
    b6q1_03bbb_odBoxOk 4
      ⟨14335, 14847, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_157 :
    b6q1_03bbb_odBoxOk 4
      ⟨14847, 15359, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_158 :
    b6q1_03bbb_odBoxOk 4
      ⟨15359, 15871, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_159 :
    b6q1_03bbb_odBoxOk 4
      ⟨15871, 16383, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_160 :
    b6q1_03bbb_odBoxOk 4
      ⟨16383, 16895, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_161 :
    b6q1_03bbb_odBoxOk 4
      ⟨16895, 17407, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_162 :
    b6q1_03bbb_odBoxOk 4
      ⟨17407, 17919, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_163 :
    b6q1_03bbb_odBoxOk 4
      ⟨17919, 18431, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_164 :
    b6q1_03bbb_odBoxOk 4
      ⟨18431, 18943, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_165 :
    b6q1_03bbb_odBoxOk 4
      ⟨18943, 19967, 512, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_166 :
    b6q1_03bbb_odBoxOk 4
      ⟨19967, 20991, 512, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_167 :
    b6q1_03bbb_odBoxOk 4
      ⟨20991, 22015, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_168 :
    b6q1_03bbb_odBoxOk 4
      ⟨22015, 23039, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_169 :
    b6q1_03bbb_odBoxOk 4
      ⟨46078, 47615, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_170 :
    b6q1_03bbb_odBoxOk 4
      ⟨47615, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 4
      48 1
      3903 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 4
      48 1
      5 1 (b6q1_03bbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_59 <|
  hr
private theorem b6q1_03bbb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 4
      48 1
      6335 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 4
      48 1
      3903 512 (b6q1_03bbb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_119 <|
  hr
private theorem b6q1_03bbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 4
      48 1
      6335 512 b6q1_03bbb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od4_170 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03bbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 4
      48 1
      5 1 b6q1_03bbb_od4_boxes = true :=
  b6q1_03bbb_od4_ok_s0 <|
  b6q1_03bbb_od4_ok_s1 <|
  b6q1_03bbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
