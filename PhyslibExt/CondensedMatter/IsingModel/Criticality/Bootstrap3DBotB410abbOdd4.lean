/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410abbCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.5184]x[1.37125,1.3725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b4_10abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10abb_od4_0 :
    b4_10abb_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_1 :
    b4_10abb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_2 :
    b4_10abb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_3 :
    b4_10abb_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_4 :
    b4_10abb_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_5 :
    b4_10abb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_6 :
    b4_10abb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_7 :
    b4_10abb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_8 :
    b4_10abb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_9 :
    b4_10abb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_10 :
    b4_10abb_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_11 :
    b4_10abb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_12 :
    b4_10abb_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_13 :
    b4_10abb_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_14 :
    b4_10abb_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_15 :
    b4_10abb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_16 :
    b4_10abb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_17 :
    b4_10abb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_18 :
    b4_10abb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_19 :
    b4_10abb_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_20 :
    b4_10abb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_21 :
    b4_10abb_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_22 :
    b4_10abb_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_23 :
    b4_10abb_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_24 :
    b4_10abb_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_25 :
    b4_10abb_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_26 :
    b4_10abb_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_27 :
    b4_10abb_odBoxOk 4
      ⟨781, 782, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_28 :
    b4_10abb_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_29 :
    b4_10abb_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_30 :
    b4_10abb_odBoxOk 4
      ⟨784, 785, 128, 42, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_31 :
    b4_10abb_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_32 :
    b4_10abb_odBoxOk 4
      ⟨1571, 1572, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_33 :
    b4_10abb_odBoxOk 4
      ⟨1572, 1573, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_34 :
    b4_10abb_odBoxOk 4
      ⟨3146, 3147, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_35 :
    b4_10abb_odBoxOk 4
      ⟨3147, 3148, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_36 :
    b4_10abb_odBoxOk 4
      ⟨3148, 3149, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_37 :
    b4_10abb_odBoxOk 4
      ⟨3149, 3151, 512, 48, 18, 2, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_38 :
    b4_10abb_odBoxOk 4
      ⟨3151, 3153, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_39 :
    b4_10abb_odBoxOk 4
      ⟨3153, 3155, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_40 :
    b4_10abb_odBoxOk 4
      ⟨3155, 3157, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_41 :
    b4_10abb_odBoxOk 4
      ⟨3157, 3161, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_42 :
    b4_10abb_odBoxOk 4
      ⟨3161, 3165, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_43 :
    b4_10abb_odBoxOk 4
      ⟨3165, 3169, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_44 :
    b4_10abb_odBoxOk 4
      ⟨3169, 3173, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_45 :
    b4_10abb_odBoxOk 4
      ⟨3173, 3181, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_46 :
    b4_10abb_odBoxOk 4
      ⟨3181, 3189, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_47 :
    b4_10abb_odBoxOk 4
      ⟨3189, 3197, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_48 :
    b4_10abb_odBoxOk 4
      ⟨3197, 3205, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_49 :
    b4_10abb_odBoxOk 4
      ⟨3205, 3213, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_50 :
    b4_10abb_odBoxOk 4
      ⟨3213, 3221, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_51 :
    b4_10abb_odBoxOk 4
      ⟨3221, 3237, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_52 :
    b4_10abb_odBoxOk 4
      ⟨3237, 3253, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_53 :
    b4_10abb_odBoxOk 4
      ⟨3253, 3269, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_54 :
    b4_10abb_odBoxOk 4
      ⟨3269, 3285, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_55 :
    b4_10abb_odBoxOk 4
      ⟨3285, 3301, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_56 :
    b4_10abb_odBoxOk 4
      ⟨3301, 3317, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_57 :
    b4_10abb_odBoxOk 4
      ⟨3317, 3333, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_58 :
    b4_10abb_odBoxOk 4
      ⟨3333, 3349, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_59 :
    b4_10abb_odBoxOk 4
      ⟨3349, 3365, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_60 :
    b4_10abb_odBoxOk 4
      ⟨3365, 3397, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_61 :
    b4_10abb_odBoxOk 4
      ⟨3397, 3429, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_62 :
    b4_10abb_odBoxOk 4
      ⟨3429, 3461, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_63 :
    b4_10abb_odBoxOk 4
      ⟨3461, 3493, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_64 :
    b4_10abb_odBoxOk 4
      ⟨3493, 3525, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_65 :
    b4_10abb_odBoxOk 4
      ⟨3525, 3557, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_66 :
    b4_10abb_odBoxOk 4
      ⟨3557, 3589, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_67 :
    b4_10abb_odBoxOk 4
      ⟨3589, 3621, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_68 :
    b4_10abb_odBoxOk 4
      ⟨3621, 3653, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_69 :
    b4_10abb_odBoxOk 4
      ⟨3653, 3685, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_70 :
    b4_10abb_odBoxOk 4
      ⟨3685, 3717, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_71 :
    b4_10abb_odBoxOk 4
      ⟨3717, 3749, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_72 :
    b4_10abb_odBoxOk 4
      ⟨3749, 3781, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_73 :
    b4_10abb_odBoxOk 4
      ⟨3781, 3813, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_74 :
    b4_10abb_odBoxOk 4
      ⟨3813, 3845, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_75 :
    b4_10abb_odBoxOk 4
      ⟨3845, 3877, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_76 :
    b4_10abb_odBoxOk 4
      ⟨3877, 3909, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_77 :
    b4_10abb_odBoxOk 4
      ⟨3909, 3941, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_78 :
    b4_10abb_odBoxOk 4
      ⟨3941, 4005, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_79 :
    b4_10abb_odBoxOk 4
      ⟨4005, 4069, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_80 :
    b4_10abb_odBoxOk 4
      ⟨4069, 4133, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_81 :
    b4_10abb_odBoxOk 4
      ⟨4133, 4197, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_82 :
    b4_10abb_odBoxOk 4
      ⟨4197, 4261, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_83 :
    b4_10abb_odBoxOk 4
      ⟨4261, 4325, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_84 :
    b4_10abb_odBoxOk 4
      ⟨4325, 4389, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_85 :
    b4_10abb_odBoxOk 4
      ⟨4389, 4453, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_86 :
    b4_10abb_odBoxOk 4
      ⟨4453, 4517, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_87 :
    b4_10abb_odBoxOk 4
      ⟨4517, 4581, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_88 :
    b4_10abb_odBoxOk 4
      ⟨4581, 4645, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_89 :
    b4_10abb_odBoxOk 4
      ⟨4645, 4709, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_90 :
    b4_10abb_odBoxOk 4
      ⟨4709, 4773, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_91 :
    b4_10abb_odBoxOk 4
      ⟨4773, 4837, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_92 :
    b4_10abb_odBoxOk 4
      ⟨4837, 4901, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_93 :
    b4_10abb_odBoxOk 4
      ⟨4901, 4965, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_94 :
    b4_10abb_odBoxOk 4
      ⟨4965, 5029, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_95 :
    b4_10abb_odBoxOk 4
      ⟨5029, 5093, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_96 :
    b4_10abb_odBoxOk 4
      ⟨5093, 5157, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_97 :
    b4_10abb_odBoxOk 4
      ⟨5157, 5221, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_98 :
    b4_10abb_odBoxOk 4
      ⟨5221, 5285, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_99 :
    b4_10abb_odBoxOk 4
      ⟨5285, 5349, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_100 :
    b4_10abb_odBoxOk 4
      ⟨5349, 5413, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_101 :
    b4_10abb_odBoxOk 4
      ⟨5413, 5477, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_102 :
    b4_10abb_odBoxOk 4
      ⟨5477, 5541, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_103 :
    b4_10abb_odBoxOk 4
      ⟨5541, 5605, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_104 :
    b4_10abb_odBoxOk 4
      ⟨5605, 5669, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_105 :
    b4_10abb_odBoxOk 4
      ⟨5669, 5733, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_106 :
    b4_10abb_odBoxOk 4
      ⟨5733, 5797, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_107 :
    b4_10abb_odBoxOk 4
      ⟨5797, 5861, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_108 :
    b4_10abb_odBoxOk 4
      ⟨5861, 5925, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_109 :
    b4_10abb_odBoxOk 4
      ⟨5925, 5989, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_110 :
    b4_10abb_odBoxOk 4
      ⟨5989, 6053, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_111 :
    b4_10abb_odBoxOk 4
      ⟨6053, 6117, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_112 :
    b4_10abb_odBoxOk 4
      ⟨6117, 6181, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_113 :
    b4_10abb_odBoxOk 4
      ⟨6181, 6245, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_114 :
    b4_10abb_odBoxOk 4
      ⟨6245, 6309, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_115 :
    b4_10abb_odBoxOk 4
      ⟨6309, 6373, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_116 :
    b4_10abb_odBoxOk 4
      ⟨6373, 6437, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_117 :
    b4_10abb_odBoxOk 4
      ⟨6437, 6565, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_118 :
    b4_10abb_odBoxOk 4
      ⟨6565, 6693, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_119 :
    b4_10abb_odBoxOk 4
      ⟨6693, 6821, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_120 :
    b4_10abb_odBoxOk 4
      ⟨6821, 6949, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_121 :
    b4_10abb_odBoxOk 4
      ⟨6949, 7077, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_122 :
    b4_10abb_odBoxOk 4
      ⟨7077, 7205, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_123 :
    b4_10abb_odBoxOk 4
      ⟨7205, 7333, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_124 :
    b4_10abb_odBoxOk 4
      ⟨7333, 7461, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_125 :
    b4_10abb_odBoxOk 4
      ⟨7461, 7589, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_126 :
    b4_10abb_odBoxOk 4
      ⟨7589, 7717, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_127 :
    b4_10abb_odBoxOk 4
      ⟨7717, 7845, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_128 :
    b4_10abb_odBoxOk 4
      ⟨7845, 7973, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_129 :
    b4_10abb_odBoxOk 4
      ⟨7973, 8101, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_130 :
    b4_10abb_odBoxOk 4
      ⟨8101, 8229, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_131 :
    b4_10abb_odBoxOk 4
      ⟨8229, 8357, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_132 :
    b4_10abb_odBoxOk 4
      ⟨8357, 8485, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_133 :
    b4_10abb_odBoxOk 4
      ⟨8485, 8613, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_134 :
    b4_10abb_odBoxOk 4
      ⟨8613, 8869, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_135 :
    b4_10abb_odBoxOk 4
      ⟨8869, 9125, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_136 :
    b4_10abb_odBoxOk 4
      ⟨9125, 9381, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_137 :
    b4_10abb_odBoxOk 4
      ⟨9381, 9637, 512, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_138 :
    b4_10abb_odBoxOk 4
      ⟨9637, 9893, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_139 :
    b4_10abb_odBoxOk 4
      ⟨9893, 10149, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_140 :
    b4_10abb_odBoxOk 4
      ⟨10149, 10405, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_141 :
    b4_10abb_odBoxOk 4
      ⟨10405, 10661, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_142 :
    b4_10abb_odBoxOk 4
      ⟨10661, 10917, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_143 :
    b4_10abb_odBoxOk 4
      ⟨10917, 11173, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_144 :
    b4_10abb_odBoxOk 4
      ⟨11173, 11429, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_145 :
    b4_10abb_odBoxOk 4
      ⟨11429, 11685, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_146 :
    b4_10abb_odBoxOk 4
      ⟨11685, 11941, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_147 :
    b4_10abb_odBoxOk 4
      ⟨11941, 12197, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_148 :
    b4_10abb_odBoxOk 4
      ⟨12197, 12453, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_149 :
    b4_10abb_odBoxOk 4
      ⟨12453, 12965, 512, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_150 :
    b4_10abb_odBoxOk 4
      ⟨12965, 13477, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_151 :
    b4_10abb_odBoxOk 4
      ⟨13477, 13989, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_152 :
    b4_10abb_odBoxOk 4
      ⟨13989, 14501, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_153 :
    b4_10abb_odBoxOk 4
      ⟨14501, 15013, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_154 :
    b4_10abb_odBoxOk 4
      ⟨15013, 15525, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_155 :
    b4_10abb_odBoxOk 4
      ⟨15525, 16037, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_156 :
    b4_10abb_odBoxOk 4
      ⟨16037, 16549, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_157 :
    b4_10abb_odBoxOk 4
      ⟨16549, 17061, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_158 :
    b4_10abb_odBoxOk 4
      ⟨17061, 17573, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_159 :
    b4_10abb_odBoxOk 4
      ⟨17573, 18085, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_160 :
    b4_10abb_odBoxOk 4
      ⟨18085, 18597, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_161 :
    b4_10abb_odBoxOk 4
      ⟨18597, 19109, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_162 :
    b4_10abb_odBoxOk 4
      ⟨19109, 19621, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_163 :
    b4_10abb_odBoxOk 4
      ⟨19621, 20645, 512, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_164 :
    b4_10abb_odBoxOk 4
      ⟨20645, 21669, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_165 :
    b4_10abb_odBoxOk 4
      ⟨21669, 22693, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_166 :
    b4_10abb_odBoxOk 4
      ⟨45386, 47269, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_167 :
    b4_10abb_odBoxOk 4
      ⟨47269, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10abb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10abb_pPos b4_10abb_pNeg b4_10abb_pPosCol b4_10abb_pNegCol
      10354 10368 27425 27450 20000 4
      48 1
      3365 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10abb_pPos b4_10abb_pNeg b4_10abb_pPosCol b4_10abb_pNegCol
      10354 10368 27425 27450 20000 4
      48 1
      5 1 (b4_10abb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_59 <|
  hr
private theorem b4_10abb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10abb_pPos b4_10abb_pNeg b4_10abb_pPosCol b4_10abb_pNegCol
      10354 10368 27425 27450 20000 4
      48 1
      6821 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10abb_pPos b4_10abb_pNeg b4_10abb_pPosCol b4_10abb_pNegCol
      10354 10368 27425 27450 20000 4
      48 1
      3365 512 (b4_10abb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_119 <|
  hr
private theorem b4_10abb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10abb_pPos b4_10abb_pNeg b4_10abb_pPosCol b4_10abb_pNegCol
      10354 10368 27425 27450 20000 4
      48 1
      6821 512 b4_10abb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10abb_od4_167 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10abb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10abb_pPos b4_10abb_pNeg b4_10abb_pPosCol b4_10abb_pNegCol
      10354 10368 27425 27450 20000 4
      48 1
      5 1 b4_10abb_od4_boxes = true :=
  b4_10abb_od4_ok_s0 <|
  b4_10abb_od4_ok_s1 <|
  b4_10abb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
