/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB05babCore

/-!
# Mixed Odd Chunk 4 for `[0.51675,0.517]x[1.367813,1.368594]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9aab_05bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_05bab_od4_0 :
    m9aab_05bab_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_1 :
    m9aab_05bab_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_2 :
    m9aab_05bab_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_3 :
    m9aab_05bab_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_4 :
    m9aab_05bab_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_5 :
    m9aab_05bab_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_6 :
    m9aab_05bab_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_7 :
    m9aab_05bab_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_8 :
    m9aab_05bab_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_9 :
    m9aab_05bab_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_10 :
    m9aab_05bab_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_11 :
    m9aab_05bab_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_12 :
    m9aab_05bab_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_13 :
    m9aab_05bab_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_14 :
    m9aab_05bab_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_15 :
    m9aab_05bab_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_16 :
    m9aab_05bab_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_17 :
    m9aab_05bab_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_18 :
    m9aab_05bab_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_19 :
    m9aab_05bab_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_20 :
    m9aab_05bab_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_21 :
    m9aab_05bab_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_22 :
    m9aab_05bab_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_23 :
    m9aab_05bab_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_24 :
    m9aab_05bab_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_25 :
    m9aab_05bab_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_26 :
    m9aab_05bab_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_27 :
    m9aab_05bab_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_28 :
    m9aab_05bab_odBoxOk 4
      ⟨1558, 1559, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_29 :
    m9aab_05bab_odBoxOk 4
      ⟨1559, 1560, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_30 :
    m9aab_05bab_odBoxOk 4
      ⟨1560, 1561, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_31 :
    m9aab_05bab_odBoxOk 4
      ⟨1561, 1562, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_32 :
    m9aab_05bab_odBoxOk 4
      ⟨3124, 3125, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_33 :
    m9aab_05bab_odBoxOk 4
      ⟨3125, 3126, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_34 :
    m9aab_05bab_odBoxOk 4
      ⟨3126, 3127, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_35 :
    m9aab_05bab_odBoxOk 4
      ⟨3127, 3129, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_36 :
    m9aab_05bab_odBoxOk 4
      ⟨3129, 3131, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_37 :
    m9aab_05bab_odBoxOk 4
      ⟨3131, 3133, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_38 :
    m9aab_05bab_odBoxOk 4
      ⟨3133, 3137, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_39 :
    m9aab_05bab_odBoxOk 4
      ⟨3137, 3141, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_40 :
    m9aab_05bab_odBoxOk 4
      ⟨3141, 3145, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_41 :
    m9aab_05bab_odBoxOk 4
      ⟨3145, 3149, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_42 :
    m9aab_05bab_odBoxOk 4
      ⟨3149, 3157, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_43 :
    m9aab_05bab_odBoxOk 4
      ⟨3157, 3165, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_44 :
    m9aab_05bab_odBoxOk 4
      ⟨3165, 3173, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_45 :
    m9aab_05bab_odBoxOk 4
      ⟨3173, 3181, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_46 :
    m9aab_05bab_odBoxOk 4
      ⟨3181, 3189, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_47 :
    m9aab_05bab_odBoxOk 4
      ⟨3189, 3205, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_48 :
    m9aab_05bab_odBoxOk 4
      ⟨3205, 3221, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_49 :
    m9aab_05bab_odBoxOk 4
      ⟨3221, 3237, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_50 :
    m9aab_05bab_odBoxOk 4
      ⟨3237, 3253, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_51 :
    m9aab_05bab_odBoxOk 4
      ⟨3253, 3269, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_52 :
    m9aab_05bab_odBoxOk 4
      ⟨3269, 3285, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_53 :
    m9aab_05bab_odBoxOk 4
      ⟨3285, 3301, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_54 :
    m9aab_05bab_odBoxOk 4
      ⟨3301, 3333, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_55 :
    m9aab_05bab_odBoxOk 4
      ⟨3333, 3365, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_56 :
    m9aab_05bab_odBoxOk 4
      ⟨3365, 3397, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_57 :
    m9aab_05bab_odBoxOk 4
      ⟨3397, 3429, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_58 :
    m9aab_05bab_odBoxOk 4
      ⟨3429, 3461, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_59 :
    m9aab_05bab_odBoxOk 4
      ⟨3461, 3493, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_60 :
    m9aab_05bab_odBoxOk 4
      ⟨3493, 3525, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_61 :
    m9aab_05bab_odBoxOk 4
      ⟨3525, 3557, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_62 :
    m9aab_05bab_odBoxOk 4
      ⟨3557, 3589, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_63 :
    m9aab_05bab_odBoxOk 4
      ⟨3589, 3621, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_64 :
    m9aab_05bab_odBoxOk 4
      ⟨3621, 3653, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_65 :
    m9aab_05bab_odBoxOk 4
      ⟨3653, 3685, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_66 :
    m9aab_05bab_odBoxOk 4
      ⟨3685, 3717, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_67 :
    m9aab_05bab_odBoxOk 4
      ⟨3717, 3749, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_68 :
    m9aab_05bab_odBoxOk 4
      ⟨3749, 3781, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_69 :
    m9aab_05bab_odBoxOk 4
      ⟨3781, 3813, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_70 :
    m9aab_05bab_odBoxOk 4
      ⟨3813, 3845, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_71 :
    m9aab_05bab_odBoxOk 4
      ⟨3845, 3909, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_72 :
    m9aab_05bab_odBoxOk 4
      ⟨3909, 3973, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_73 :
    m9aab_05bab_odBoxOk 4
      ⟨3973, 4037, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_74 :
    m9aab_05bab_odBoxOk 4
      ⟨4037, 4101, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_75 :
    m9aab_05bab_odBoxOk 4
      ⟨4101, 4165, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_76 :
    m9aab_05bab_odBoxOk 4
      ⟨4165, 4229, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_77 :
    m9aab_05bab_odBoxOk 4
      ⟨4229, 4293, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_78 :
    m9aab_05bab_odBoxOk 4
      ⟨4293, 4357, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_79 :
    m9aab_05bab_odBoxOk 4
      ⟨4357, 4421, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_80 :
    m9aab_05bab_odBoxOk 4
      ⟨4421, 4485, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_81 :
    m9aab_05bab_odBoxOk 4
      ⟨4485, 4549, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_82 :
    m9aab_05bab_odBoxOk 4
      ⟨4549, 4613, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_83 :
    m9aab_05bab_odBoxOk 4
      ⟨4613, 4677, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_84 :
    m9aab_05bab_odBoxOk 4
      ⟨4677, 4741, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_85 :
    m9aab_05bab_odBoxOk 4
      ⟨4741, 4773, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_86 :
    m9aab_05bab_odBoxOk 4
      ⟨4773, 4805, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_87 :
    m9aab_05bab_odBoxOk 4
      ⟨4805, 4837, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_88 :
    m9aab_05bab_odBoxOk 4
      ⟨4837, 4869, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_89 :
    m9aab_05bab_odBoxOk 4
      ⟨4869, 4901, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_90 :
    m9aab_05bab_odBoxOk 4
      ⟨4901, 4933, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_91 :
    m9aab_05bab_odBoxOk 4
      ⟨4933, 4965, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_92 :
    m9aab_05bab_odBoxOk 4
      ⟨4965, 4997, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_93 :
    m9aab_05bab_odBoxOk 4
      ⟨4997, 5029, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_94 :
    m9aab_05bab_odBoxOk 4
      ⟨5029, 5061, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_95 :
    m9aab_05bab_odBoxOk 4
      ⟨5061, 5093, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_96 :
    m9aab_05bab_odBoxOk 4
      ⟨5093, 5125, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_97 :
    m9aab_05bab_odBoxOk 4
      ⟨5125, 5157, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_98 :
    m9aab_05bab_odBoxOk 4
      ⟨5157, 5189, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_99 :
    m9aab_05bab_odBoxOk 4
      ⟨5189, 5221, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_100 :
    m9aab_05bab_odBoxOk 4
      ⟨5221, 5253, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_101 :
    m9aab_05bab_odBoxOk 4
      ⟨5253, 5285, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_102 :
    m9aab_05bab_odBoxOk 4
      ⟨5285, 5317, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_103 :
    m9aab_05bab_odBoxOk 4
      ⟨5317, 5349, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_104 :
    m9aab_05bab_odBoxOk 4
      ⟨5349, 5381, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_105 :
    m9aab_05bab_odBoxOk 4
      ⟨5381, 5413, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_106 :
    m9aab_05bab_odBoxOk 4
      ⟨5413, 5445, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_107 :
    m9aab_05bab_odBoxOk 4
      ⟨5445, 5477, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_108 :
    m9aab_05bab_odBoxOk 4
      ⟨5477, 5541, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_109 :
    m9aab_05bab_odBoxOk 4
      ⟨5541, 5605, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_110 :
    m9aab_05bab_odBoxOk 4
      ⟨5605, 5669, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_111 :
    m9aab_05bab_odBoxOk 4
      ⟨5669, 5733, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_112 :
    m9aab_05bab_odBoxOk 4
      ⟨5733, 5797, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_113 :
    m9aab_05bab_odBoxOk 4
      ⟨5797, 5861, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_114 :
    m9aab_05bab_odBoxOk 4
      ⟨5861, 5925, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_115 :
    m9aab_05bab_odBoxOk 4
      ⟨5925, 5989, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_116 :
    m9aab_05bab_odBoxOk 4
      ⟨5989, 6053, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_117 :
    m9aab_05bab_odBoxOk 4
      ⟨6053, 6117, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_118 :
    m9aab_05bab_odBoxOk 4
      ⟨6117, 6181, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_119 :
    m9aab_05bab_odBoxOk 4
      ⟨6181, 6245, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_120 :
    m9aab_05bab_odBoxOk 4
      ⟨6245, 6309, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_121 :
    m9aab_05bab_odBoxOk 4
      ⟨6309, 6373, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_122 :
    m9aab_05bab_odBoxOk 4
      ⟨6373, 6437, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_123 :
    m9aab_05bab_odBoxOk 4
      ⟨6437, 6501, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_124 :
    m9aab_05bab_odBoxOk 4
      ⟨6501, 6565, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_125 :
    m9aab_05bab_odBoxOk 4
      ⟨6565, 6629, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_126 :
    m9aab_05bab_odBoxOk 4
      ⟨6629, 6693, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_127 :
    m9aab_05bab_odBoxOk 4
      ⟨6693, 6821, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_128 :
    m9aab_05bab_odBoxOk 4
      ⟨6821, 6949, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_129 :
    m9aab_05bab_odBoxOk 4
      ⟨6949, 7077, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_130 :
    m9aab_05bab_odBoxOk 4
      ⟨7077, 7205, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_131 :
    m9aab_05bab_odBoxOk 4
      ⟨7205, 7333, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_132 :
    m9aab_05bab_odBoxOk 4
      ⟨7333, 7461, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_133 :
    m9aab_05bab_odBoxOk 4
      ⟨7461, 7589, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_134 :
    m9aab_05bab_odBoxOk 4
      ⟨7589, 7717, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_135 :
    m9aab_05bab_odBoxOk 4
      ⟨7717, 7845, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_136 :
    m9aab_05bab_odBoxOk 4
      ⟨7845, 7973, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_137 :
    m9aab_05bab_odBoxOk 4
      ⟨7973, 8101, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_138 :
    m9aab_05bab_odBoxOk 4
      ⟨8101, 8229, 512, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_139 :
    m9aab_05bab_odBoxOk 4
      ⟨8229, 8357, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_140 :
    m9aab_05bab_odBoxOk 4
      ⟨8357, 8485, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_141 :
    m9aab_05bab_odBoxOk 4
      ⟨8485, 8613, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_142 :
    m9aab_05bab_odBoxOk 4
      ⟨8613, 8741, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_143 :
    m9aab_05bab_odBoxOk 4
      ⟨8741, 8869, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_144 :
    m9aab_05bab_odBoxOk 4
      ⟨8869, 9125, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_145 :
    m9aab_05bab_odBoxOk 4
      ⟨9125, 9381, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_146 :
    m9aab_05bab_odBoxOk 4
      ⟨9381, 9637, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_147 :
    m9aab_05bab_odBoxOk 4
      ⟨9637, 9893, 512, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_148 :
    m9aab_05bab_odBoxOk 4
      ⟨9893, 10149, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_149 :
    m9aab_05bab_odBoxOk 4
      ⟨10149, 10405, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_150 :
    m9aab_05bab_odBoxOk 4
      ⟨10405, 10661, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_151 :
    m9aab_05bab_odBoxOk 4
      ⟨10661, 10917, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_152 :
    m9aab_05bab_odBoxOk 4
      ⟨10917, 11173, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_153 :
    m9aab_05bab_odBoxOk 4
      ⟨11173, 11429, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_154 :
    m9aab_05bab_odBoxOk 4
      ⟨11429, 11685, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_155 :
    m9aab_05bab_odBoxOk 4
      ⟨11685, 11941, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_156 :
    m9aab_05bab_odBoxOk 4
      ⟨11941, 12197, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_157 :
    m9aab_05bab_odBoxOk 4
      ⟨12197, 12453, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_158 :
    m9aab_05bab_odBoxOk 4
      ⟨12453, 12709, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_159 :
    m9aab_05bab_odBoxOk 4
      ⟨12709, 12965, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_160 :
    m9aab_05bab_odBoxOk 4
      ⟨12965, 13221, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_161 :
    m9aab_05bab_odBoxOk 4
      ⟨13221, 13477, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_162 :
    m9aab_05bab_odBoxOk 4
      ⟨13477, 13989, 512, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_163 :
    m9aab_05bab_odBoxOk 4
      ⟨13989, 14501, 512, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_164 :
    m9aab_05bab_odBoxOk 4
      ⟨14501, 15013, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_165 :
    m9aab_05bab_odBoxOk 4
      ⟨15013, 15525, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_166 :
    m9aab_05bab_odBoxOk 4
      ⟨15525, 16037, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_167 :
    m9aab_05bab_odBoxOk 4
      ⟨16037, 16549, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_168 :
    m9aab_05bab_odBoxOk 4
      ⟨16549, 17061, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_169 :
    m9aab_05bab_odBoxOk 4
      ⟨17061, 17573, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_170 :
    m9aab_05bab_odBoxOk 4
      ⟨17573, 18085, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_171 :
    m9aab_05bab_odBoxOk 4
      ⟨18085, 18597, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_172 :
    m9aab_05bab_odBoxOk 4
      ⟨18597, 19109, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_173 :
    m9aab_05bab_odBoxOk 4
      ⟨19109, 19621, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_174 :
    m9aab_05bab_odBoxOk 4
      ⟨19621, 20133, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_175 :
    m9aab_05bab_odBoxOk 4
      ⟨20133, 20645, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_176 :
    m9aab_05bab_odBoxOk 4
      ⟨20645, 21157, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_177 :
    m9aab_05bab_odBoxOk 4
      ⟨21157, 21669, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_178 :
    m9aab_05bab_odBoxOk 4
      ⟨21669, 22181, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_179 :
    m9aab_05bab_odBoxOk 4
      ⟨22181, 22693, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_180 :
    m9aab_05bab_odBoxOk 4
      ⟨22693, 23717, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_181 :
    m9aab_05bab_odBoxOk 4
      ⟨23717, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 4
      48 1
      3493 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 4
      48 1
      5 1 (m9aab_05bab_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_59 <|
  hr
private theorem m9aab_05bab_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 4
      48 1
      6245 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 4
      48 1
      3493 512 (m9aab_05bab_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_119 <|
  hr
private theorem m9aab_05bab_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 4
      48 1
      22693 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 4
      48 1
      6245 512 (m9aab_05bab_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_179 <|
  hr
private theorem m9aab_05bab_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 4
      48 1
      22693 512 m9aab_05bab_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od4_181 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_05bab_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 4
      48 1
      5 1 m9aab_05bab_od4_boxes = true :=
  m9aab_05bab_od4_ok_s0 <|
  m9aab_05bab_od4_ok_s1 <|
  m9aab_05bab_od4_ok_s2 <|
  m9aab_05bab_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
