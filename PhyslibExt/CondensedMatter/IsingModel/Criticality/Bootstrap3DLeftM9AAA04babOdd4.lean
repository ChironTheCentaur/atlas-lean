/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA04babCore

/-!
# Mixed Odd Chunk 4 for `[0.51675,0.517]x[1.36,1.360781]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9aaa_04bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_04bab_od4_0 :
    m9aaa_04bab_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_1 :
    m9aaa_04bab_odBoxOk 4
      ⟨41, 42, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_2 :
    m9aaa_04bab_odBoxOk 4
      ⟨42, 43, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_3 :
    m9aaa_04bab_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_4 :
    m9aaa_04bab_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_5 :
    m9aaa_04bab_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_6 :
    m9aaa_04bab_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_7 :
    m9aaa_04bab_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_8 :
    m9aaa_04bab_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_9 :
    m9aaa_04bab_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_10 :
    m9aaa_04bab_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_11 :
    m9aaa_04bab_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_12 :
    m9aaa_04bab_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_13 :
    m9aaa_04bab_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_14 :
    m9aaa_04bab_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_15 :
    m9aaa_04bab_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_16 :
    m9aaa_04bab_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_17 :
    m9aaa_04bab_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_18 :
    m9aaa_04bab_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_19 :
    m9aaa_04bab_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_20 :
    m9aaa_04bab_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_21 :
    m9aaa_04bab_odBoxOk 4
      ⟨777, 778, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_22 :
    m9aaa_04bab_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_23 :
    m9aaa_04bab_odBoxOk 4
      ⟨779, 780, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_24 :
    m9aaa_04bab_odBoxOk 4
      ⟨1560, 1561, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_25 :
    m9aaa_04bab_odBoxOk 4
      ⟨1561, 1562, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_26 :
    m9aaa_04bab_odBoxOk 4
      ⟨1562, 1563, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_27 :
    m9aaa_04bab_odBoxOk 4
      ⟨3126, 3127, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_28 :
    m9aaa_04bab_odBoxOk 4
      ⟨3127, 3128, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_29 :
    m9aaa_04bab_odBoxOk 4
      ⟨3128, 3129, 512, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_30 :
    m9aaa_04bab_odBoxOk 4
      ⟨3129, 3130, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_31 :
    m9aaa_04bab_odBoxOk 4
      ⟨3130, 3131, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_32 :
    m9aaa_04bab_odBoxOk 4
      ⟨3131, 3133, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_33 :
    m9aaa_04bab_odBoxOk 4
      ⟨3133, 3135, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_34 :
    m9aaa_04bab_odBoxOk 4
      ⟨3135, 3139, 512, 42, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_35 :
    m9aaa_04bab_odBoxOk 4
      ⟨3139, 3143, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_36 :
    m9aaa_04bab_odBoxOk 4
      ⟨3143, 3147, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_37 :
    m9aaa_04bab_odBoxOk 4
      ⟨3147, 3151, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_38 :
    m9aaa_04bab_odBoxOk 4
      ⟨3151, 3159, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_39 :
    m9aaa_04bab_odBoxOk 4
      ⟨3159, 3167, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_40 :
    m9aaa_04bab_odBoxOk 4
      ⟨3167, 3175, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_41 :
    m9aaa_04bab_odBoxOk 4
      ⟨3175, 3183, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_42 :
    m9aaa_04bab_odBoxOk 4
      ⟨3183, 3199, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_43 :
    m9aaa_04bab_odBoxOk 4
      ⟨3199, 3215, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_44 :
    m9aaa_04bab_odBoxOk 4
      ⟨3215, 3231, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_45 :
    m9aaa_04bab_odBoxOk 4
      ⟨3231, 3247, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_46 :
    m9aaa_04bab_odBoxOk 4
      ⟨3247, 3263, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_47 :
    m9aaa_04bab_odBoxOk 4
      ⟨3263, 3279, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_48 :
    m9aaa_04bab_odBoxOk 4
      ⟨3279, 3295, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_49 :
    m9aaa_04bab_odBoxOk 4
      ⟨3295, 3327, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_50 :
    m9aaa_04bab_odBoxOk 4
      ⟨3327, 3359, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_51 :
    m9aaa_04bab_odBoxOk 4
      ⟨3359, 3391, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_52 :
    m9aaa_04bab_odBoxOk 4
      ⟨3391, 3423, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_53 :
    m9aaa_04bab_odBoxOk 4
      ⟨3423, 3455, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_54 :
    m9aaa_04bab_odBoxOk 4
      ⟨3455, 3487, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_55 :
    m9aaa_04bab_odBoxOk 4
      ⟨3487, 3519, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_56 :
    m9aaa_04bab_odBoxOk 4
      ⟨3519, 3551, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_57 :
    m9aaa_04bab_odBoxOk 4
      ⟨3551, 3583, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_58 :
    m9aaa_04bab_odBoxOk 4
      ⟨3583, 3615, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_59 :
    m9aaa_04bab_odBoxOk 4
      ⟨3615, 3647, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_60 :
    m9aaa_04bab_odBoxOk 4
      ⟨3647, 3679, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_61 :
    m9aaa_04bab_odBoxOk 4
      ⟨3679, 3711, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_62 :
    m9aaa_04bab_odBoxOk 4
      ⟨3711, 3743, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_63 :
    m9aaa_04bab_odBoxOk 4
      ⟨3743, 3775, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_64 :
    m9aaa_04bab_odBoxOk 4
      ⟨3775, 3839, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_65 :
    m9aaa_04bab_odBoxOk 4
      ⟨3839, 3903, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_66 :
    m9aaa_04bab_odBoxOk 4
      ⟨3903, 3967, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_67 :
    m9aaa_04bab_odBoxOk 4
      ⟨3967, 4031, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_68 :
    m9aaa_04bab_odBoxOk 4
      ⟨4031, 4095, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_69 :
    m9aaa_04bab_odBoxOk 4
      ⟨4095, 4159, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_70 :
    m9aaa_04bab_odBoxOk 4
      ⟨4159, 4223, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_71 :
    m9aaa_04bab_odBoxOk 4
      ⟨4223, 4287, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_72 :
    m9aaa_04bab_odBoxOk 4
      ⟨4287, 4351, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_73 :
    m9aaa_04bab_odBoxOk 4
      ⟨4351, 4415, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_74 :
    m9aaa_04bab_odBoxOk 4
      ⟨4415, 4479, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_75 :
    m9aaa_04bab_odBoxOk 4
      ⟨4479, 4543, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_76 :
    m9aaa_04bab_odBoxOk 4
      ⟨4543, 4607, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_77 :
    m9aaa_04bab_odBoxOk 4
      ⟨4607, 4671, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_78 :
    m9aaa_04bab_odBoxOk 4
      ⟨4671, 4735, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_79 :
    m9aaa_04bab_odBoxOk 4
      ⟨4735, 4799, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_80 :
    m9aaa_04bab_odBoxOk 4
      ⟨4799, 4863, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_81 :
    m9aaa_04bab_odBoxOk 4
      ⟨4863, 4927, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_82 :
    m9aaa_04bab_odBoxOk 4
      ⟨4927, 4991, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_83 :
    m9aaa_04bab_odBoxOk 4
      ⟨4991, 5055, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_84 :
    m9aaa_04bab_odBoxOk 4
      ⟨5055, 5119, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_85 :
    m9aaa_04bab_odBoxOk 4
      ⟨5119, 5183, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_86 :
    m9aaa_04bab_odBoxOk 4
      ⟨5183, 5247, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_87 :
    m9aaa_04bab_odBoxOk 4
      ⟨5247, 5311, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_88 :
    m9aaa_04bab_odBoxOk 4
      ⟨5311, 5375, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_89 :
    m9aaa_04bab_odBoxOk 4
      ⟨5375, 5439, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_90 :
    m9aaa_04bab_odBoxOk 4
      ⟨5439, 5503, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_91 :
    m9aaa_04bab_odBoxOk 4
      ⟨5503, 5567, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_92 :
    m9aaa_04bab_odBoxOk 4
      ⟨5567, 5631, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_93 :
    m9aaa_04bab_odBoxOk 4
      ⟨5631, 5695, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_94 :
    m9aaa_04bab_odBoxOk 4
      ⟨5695, 5759, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_95 :
    m9aaa_04bab_odBoxOk 4
      ⟨5759, 5823, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_96 :
    m9aaa_04bab_odBoxOk 4
      ⟨5823, 5887, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_97 :
    m9aaa_04bab_odBoxOk 4
      ⟨5887, 5951, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_98 :
    m9aaa_04bab_odBoxOk 4
      ⟨5951, 6015, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_99 :
    m9aaa_04bab_odBoxOk 4
      ⟨6015, 6079, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_100 :
    m9aaa_04bab_odBoxOk 4
      ⟨6079, 6143, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_101 :
    m9aaa_04bab_odBoxOk 4
      ⟨6143, 6207, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_102 :
    m9aaa_04bab_odBoxOk 4
      ⟨6207, 6271, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_103 :
    m9aaa_04bab_odBoxOk 4
      ⟨6271, 6335, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_104 :
    m9aaa_04bab_odBoxOk 4
      ⟨6335, 6399, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_105 :
    m9aaa_04bab_odBoxOk 4
      ⟨6399, 6463, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_106 :
    m9aaa_04bab_odBoxOk 4
      ⟨6463, 6591, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_107 :
    m9aaa_04bab_odBoxOk 4
      ⟨6591, 6719, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_108 :
    m9aaa_04bab_odBoxOk 4
      ⟨6719, 6847, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_109 :
    m9aaa_04bab_odBoxOk 4
      ⟨6847, 6975, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_110 :
    m9aaa_04bab_odBoxOk 4
      ⟨6975, 7103, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_111 :
    m9aaa_04bab_odBoxOk 4
      ⟨7103, 7231, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_112 :
    m9aaa_04bab_odBoxOk 4
      ⟨7231, 7359, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_113 :
    m9aaa_04bab_odBoxOk 4
      ⟨7359, 7487, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_114 :
    m9aaa_04bab_odBoxOk 4
      ⟨7487, 7615, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_115 :
    m9aaa_04bab_odBoxOk 4
      ⟨7615, 7743, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_116 :
    m9aaa_04bab_odBoxOk 4
      ⟨7743, 7871, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_117 :
    m9aaa_04bab_odBoxOk 4
      ⟨7871, 7999, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_118 :
    m9aaa_04bab_odBoxOk 4
      ⟨7999, 8127, 512, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_119 :
    m9aaa_04bab_odBoxOk 4
      ⟨8127, 8255, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_120 :
    m9aaa_04bab_odBoxOk 4
      ⟨8255, 8383, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_121 :
    m9aaa_04bab_odBoxOk 4
      ⟨8383, 8511, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_122 :
    m9aaa_04bab_odBoxOk 4
      ⟨8511, 8639, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_123 :
    m9aaa_04bab_odBoxOk 4
      ⟨8639, 8895, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_124 :
    m9aaa_04bab_odBoxOk 4
      ⟨8895, 9151, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_125 :
    m9aaa_04bab_odBoxOk 4
      ⟨9151, 9407, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_126 :
    m9aaa_04bab_odBoxOk 4
      ⟨9407, 9663, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_127 :
    m9aaa_04bab_odBoxOk 4
      ⟨9663, 9919, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_128 :
    m9aaa_04bab_odBoxOk 4
      ⟨9919, 10175, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_129 :
    m9aaa_04bab_odBoxOk 4
      ⟨10175, 10431, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_130 :
    m9aaa_04bab_odBoxOk 4
      ⟨10431, 10687, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_131 :
    m9aaa_04bab_odBoxOk 4
      ⟨10687, 10943, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_132 :
    m9aaa_04bab_odBoxOk 4
      ⟨10943, 11199, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_133 :
    m9aaa_04bab_odBoxOk 4
      ⟨11199, 11455, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_134 :
    m9aaa_04bab_odBoxOk 4
      ⟨11455, 11711, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_135 :
    m9aaa_04bab_odBoxOk 4
      ⟨11711, 11967, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_136 :
    m9aaa_04bab_odBoxOk 4
      ⟨11967, 12223, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_137 :
    m9aaa_04bab_odBoxOk 4
      ⟨12223, 12479, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_138 :
    m9aaa_04bab_odBoxOk 4
      ⟨12479, 12735, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_139 :
    m9aaa_04bab_odBoxOk 4
      ⟨12735, 13247, 512, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_140 :
    m9aaa_04bab_odBoxOk 4
      ⟨13247, 13759, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_141 :
    m9aaa_04bab_odBoxOk 4
      ⟨13759, 14271, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_142 :
    m9aaa_04bab_odBoxOk 4
      ⟨14271, 14783, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_143 :
    m9aaa_04bab_odBoxOk 4
      ⟨14783, 15295, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_144 :
    m9aaa_04bab_odBoxOk 4
      ⟨15295, 15807, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_145 :
    m9aaa_04bab_odBoxOk 4
      ⟨15807, 16319, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_146 :
    m9aaa_04bab_odBoxOk 4
      ⟨16319, 16831, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_147 :
    m9aaa_04bab_odBoxOk 4
      ⟨16831, 17343, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_148 :
    m9aaa_04bab_odBoxOk 4
      ⟨17343, 17855, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_149 :
    m9aaa_04bab_odBoxOk 4
      ⟨17855, 18367, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_150 :
    m9aaa_04bab_odBoxOk 4
      ⟨18367, 18879, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_151 :
    m9aaa_04bab_odBoxOk 4
      ⟨18879, 19391, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_152 :
    m9aaa_04bab_odBoxOk 4
      ⟨19391, 19903, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_153 :
    m9aaa_04bab_odBoxOk 4
      ⟨19903, 20415, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_154 :
    m9aaa_04bab_odBoxOk 4
      ⟨20415, 20927, 512, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_155 :
    m9aaa_04bab_odBoxOk 4
      ⟨20927, 21951, 512, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_156 :
    m9aaa_04bab_odBoxOk 4
      ⟨21951, 22975, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_157 :
    m9aaa_04bab_odBoxOk 4
      ⟨45950, 47551, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_158 :
    m9aaa_04bab_odBoxOk 4
      ⟨47551, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bab_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04bab_pPos m9aaa_04bab_pNeg m9aaa_04bab_pPosCol m9aaa_04bab_pNegCol
      16536 16544 43520 43545 32000 4
      48 1
      3647 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04bab_pPos m9aaa_04bab_pNeg m9aaa_04bab_pPosCol m9aaa_04bab_pNegCol
      16536 16544 43520 43545 32000 4
      48 1
      5 1 (m9aaa_04bab_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_59 <|
  hr
private theorem m9aaa_04bab_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04bab_pPos m9aaa_04bab_pNeg m9aaa_04bab_pPosCol m9aaa_04bab_pNegCol
      16536 16544 43520 43545 32000 4
      48 1
      8255 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04bab_pPos m9aaa_04bab_pNeg m9aaa_04bab_pPosCol m9aaa_04bab_pNegCol
      16536 16544 43520 43545 32000 4
      48 1
      3647 512 (m9aaa_04bab_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_119 <|
  hr
private theorem m9aaa_04bab_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04bab_pPos m9aaa_04bab_pNeg m9aaa_04bab_pPosCol m9aaa_04bab_pNegCol
      16536 16544 43520 43545 32000 4
      48 1
      8255 512 m9aaa_04bab_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bab_od4_158 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_04bab_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04bab_pPos m9aaa_04bab_pNeg m9aaa_04bab_pPosCol m9aaa_04bab_pNegCol
      16536 16544 43520 43545 32000 4
      48 1
      5 1 m9aaa_04bab_od4_boxes = true :=
  m9aaa_04bab_od4_ok_s0 <|
  m9aaa_04bab_od4_ok_s1 <|
  m9aaa_04bab_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
