/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR103abaCore

/-!
# Mixed Odd Chunk 4 for `[0.514625,0.515]x[1.365,1.365375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7hr1_03aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_03aba_od4_0 :
    m7hr1_03aba_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_1 :
    m7hr1_03aba_odBoxOk 4
      ⟨81, 83, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_2 :
    m7hr1_03aba_odBoxOk 4
      ⟨83, 85, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_3 :
    m7hr1_03aba_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_4 :
    m7hr1_03aba_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_5 :
    m7hr1_03aba_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_6 :
    m7hr1_03aba_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_7 :
    m7hr1_03aba_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_8 :
    m7hr1_03aba_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_9 :
    m7hr1_03aba_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_10 :
    m7hr1_03aba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_11 :
    m7hr1_03aba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_12 :
    m7hr1_03aba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_13 :
    m7hr1_03aba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_14 :
    m7hr1_03aba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_15 :
    m7hr1_03aba_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_16 :
    m7hr1_03aba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_17 :
    m7hr1_03aba_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_18 :
    m7hr1_03aba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_19 :
    m7hr1_03aba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_20 :
    m7hr1_03aba_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_21 :
    m7hr1_03aba_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_22 :
    m7hr1_03aba_odBoxOk 4
      ⟨778, 779, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_23 :
    m7hr1_03aba_odBoxOk 4
      ⟨1558, 1559, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_24 :
    m7hr1_03aba_odBoxOk 4
      ⟨1559, 1560, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_25 :
    m7hr1_03aba_odBoxOk 4
      ⟨3120, 3121, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_26 :
    m7hr1_03aba_odBoxOk 4
      ⟨3121, 3122, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_27 :
    m7hr1_03aba_odBoxOk 4
      ⟨6244, 6245, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_28 :
    m7hr1_03aba_odBoxOk 4
      ⟨6245, 6246, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_29 :
    m7hr1_03aba_odBoxOk 4
      ⟨3123, 3124, 512, 48, 19, 2, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_30 :
    m7hr1_03aba_odBoxOk 4
      ⟨3124, 3125, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_31 :
    m7hr1_03aba_odBoxOk 4
      ⟨3125, 3127, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_32 :
    m7hr1_03aba_odBoxOk 4
      ⟨3127, 3129, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_33 :
    m7hr1_03aba_odBoxOk 4
      ⟨3129, 3133, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_34 :
    m7hr1_03aba_odBoxOk 4
      ⟨3133, 3137, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_35 :
    m7hr1_03aba_odBoxOk 4
      ⟨3137, 3141, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_36 :
    m7hr1_03aba_odBoxOk 4
      ⟨3141, 3149, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_37 :
    m7hr1_03aba_odBoxOk 4
      ⟨3149, 3157, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_38 :
    m7hr1_03aba_odBoxOk 4
      ⟨3157, 3165, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_39 :
    m7hr1_03aba_odBoxOk 4
      ⟨3165, 3173, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_40 :
    m7hr1_03aba_odBoxOk 4
      ⟨3173, 3189, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_41 :
    m7hr1_03aba_odBoxOk 4
      ⟨3189, 3205, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_42 :
    m7hr1_03aba_odBoxOk 4
      ⟨3205, 3221, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_43 :
    m7hr1_03aba_odBoxOk 4
      ⟨3221, 3237, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_44 :
    m7hr1_03aba_odBoxOk 4
      ⟨3237, 3253, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_45 :
    m7hr1_03aba_odBoxOk 4
      ⟨3253, 3285, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_46 :
    m7hr1_03aba_odBoxOk 4
      ⟨3285, 3317, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_47 :
    m7hr1_03aba_odBoxOk 4
      ⟨3317, 3349, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_48 :
    m7hr1_03aba_odBoxOk 4
      ⟨3349, 3381, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_49 :
    m7hr1_03aba_odBoxOk 4
      ⟨3381, 3413, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_50 :
    m7hr1_03aba_odBoxOk 4
      ⟨3413, 3445, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_51 :
    m7hr1_03aba_odBoxOk 4
      ⟨3445, 3477, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_52 :
    m7hr1_03aba_odBoxOk 4
      ⟨3477, 3509, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_53 :
    m7hr1_03aba_odBoxOk 4
      ⟨3509, 3541, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_54 :
    m7hr1_03aba_odBoxOk 4
      ⟨3541, 3605, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_55 :
    m7hr1_03aba_odBoxOk 4
      ⟨3605, 3669, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_56 :
    m7hr1_03aba_odBoxOk 4
      ⟨3669, 3733, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_57 :
    m7hr1_03aba_odBoxOk 4
      ⟨3733, 3797, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_58 :
    m7hr1_03aba_odBoxOk 4
      ⟨3797, 3861, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_59 :
    m7hr1_03aba_odBoxOk 4
      ⟨3861, 3925, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_60 :
    m7hr1_03aba_odBoxOk 4
      ⟨3925, 3989, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_61 :
    m7hr1_03aba_odBoxOk 4
      ⟨3989, 4053, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_62 :
    m7hr1_03aba_odBoxOk 4
      ⟨4053, 4117, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_63 :
    m7hr1_03aba_odBoxOk 4
      ⟨4117, 4181, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_64 :
    m7hr1_03aba_odBoxOk 4
      ⟨4181, 4245, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_65 :
    m7hr1_03aba_odBoxOk 4
      ⟨4245, 4309, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_66 :
    m7hr1_03aba_odBoxOk 4
      ⟨4309, 4373, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_67 :
    m7hr1_03aba_odBoxOk 4
      ⟨4373, 4437, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_68 :
    m7hr1_03aba_odBoxOk 4
      ⟨4437, 4501, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_69 :
    m7hr1_03aba_odBoxOk 4
      ⟨4501, 4565, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_70 :
    m7hr1_03aba_odBoxOk 4
      ⟨4565, 4629, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_71 :
    m7hr1_03aba_odBoxOk 4
      ⟨4629, 4693, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_72 :
    m7hr1_03aba_odBoxOk 4
      ⟨4693, 4757, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_73 :
    m7hr1_03aba_odBoxOk 4
      ⟨4757, 4821, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_74 :
    m7hr1_03aba_odBoxOk 4
      ⟨4821, 4885, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_75 :
    m7hr1_03aba_odBoxOk 4
      ⟨4885, 4949, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_76 :
    m7hr1_03aba_odBoxOk 4
      ⟨4949, 5013, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_77 :
    m7hr1_03aba_odBoxOk 4
      ⟨5013, 5077, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_78 :
    m7hr1_03aba_odBoxOk 4
      ⟨5077, 5141, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_79 :
    m7hr1_03aba_odBoxOk 4
      ⟨5141, 5205, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_80 :
    m7hr1_03aba_odBoxOk 4
      ⟨5205, 5269, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_81 :
    m7hr1_03aba_odBoxOk 4
      ⟨5269, 5333, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_82 :
    m7hr1_03aba_odBoxOk 4
      ⟨5333, 5397, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_83 :
    m7hr1_03aba_odBoxOk 4
      ⟨5397, 5461, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_84 :
    m7hr1_03aba_odBoxOk 4
      ⟨5461, 5525, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_85 :
    m7hr1_03aba_odBoxOk 4
      ⟨5525, 5589, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_86 :
    m7hr1_03aba_odBoxOk 4
      ⟨5589, 5653, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_87 :
    m7hr1_03aba_odBoxOk 4
      ⟨5653, 5717, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_88 :
    m7hr1_03aba_odBoxOk 4
      ⟨5717, 5781, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_89 :
    m7hr1_03aba_odBoxOk 4
      ⟨5781, 5845, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_90 :
    m7hr1_03aba_odBoxOk 4
      ⟨5845, 5909, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_91 :
    m7hr1_03aba_odBoxOk 4
      ⟨5909, 6037, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_92 :
    m7hr1_03aba_odBoxOk 4
      ⟨6037, 6165, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_93 :
    m7hr1_03aba_odBoxOk 4
      ⟨6165, 6293, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_94 :
    m7hr1_03aba_odBoxOk 4
      ⟨6293, 6421, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_95 :
    m7hr1_03aba_odBoxOk 4
      ⟨6421, 6549, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_96 :
    m7hr1_03aba_odBoxOk 4
      ⟨6549, 6677, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_97 :
    m7hr1_03aba_odBoxOk 4
      ⟨6677, 6805, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_98 :
    m7hr1_03aba_odBoxOk 4
      ⟨6805, 6933, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_99 :
    m7hr1_03aba_odBoxOk 4
      ⟨6933, 7061, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_100 :
    m7hr1_03aba_odBoxOk 4
      ⟨7061, 7189, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_101 :
    m7hr1_03aba_odBoxOk 4
      ⟨7189, 7317, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_102 :
    m7hr1_03aba_odBoxOk 4
      ⟨7317, 7573, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_103 :
    m7hr1_03aba_odBoxOk 4
      ⟨7573, 7829, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_104 :
    m7hr1_03aba_odBoxOk 4
      ⟨7829, 8085, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_105 :
    m7hr1_03aba_odBoxOk 4
      ⟨8085, 8341, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_106 :
    m7hr1_03aba_odBoxOk 4
      ⟨8341, 8597, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_107 :
    m7hr1_03aba_odBoxOk 4
      ⟨8597, 8853, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_108 :
    m7hr1_03aba_odBoxOk 4
      ⟨8853, 9109, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_109 :
    m7hr1_03aba_odBoxOk 4
      ⟨9109, 9365, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_110 :
    m7hr1_03aba_odBoxOk 4
      ⟨9365, 9621, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_111 :
    m7hr1_03aba_odBoxOk 4
      ⟨9621, 10133, 512, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_112 :
    m7hr1_03aba_odBoxOk 4
      ⟨10133, 10645, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_113 :
    m7hr1_03aba_odBoxOk 4
      ⟨10645, 11157, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_114 :
    m7hr1_03aba_odBoxOk 4
      ⟨11157, 11669, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_115 :
    m7hr1_03aba_odBoxOk 4
      ⟨11669, 12181, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_116 :
    m7hr1_03aba_odBoxOk 4
      ⟨12181, 12693, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_117 :
    m7hr1_03aba_odBoxOk 4
      ⟨12693, 13205, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_118 :
    m7hr1_03aba_odBoxOk 4
      ⟨13205, 13717, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_119 :
    m7hr1_03aba_odBoxOk 4
      ⟨13717, 14229, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_120 :
    m7hr1_03aba_odBoxOk 4
      ⟨14229, 14741, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_121 :
    m7hr1_03aba_odBoxOk 4
      ⟨14741, 15765, 512, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_122 :
    m7hr1_03aba_odBoxOk 4
      ⟨15765, 16789, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_123 :
    m7hr1_03aba_odBoxOk 4
      ⟨16789, 17813, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_124 :
    m7hr1_03aba_odBoxOk 4
      ⟨17813, 18837, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_125 :
    m7hr1_03aba_odBoxOk 4
      ⟨18837, 19861, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_126 :
    m7hr1_03aba_odBoxOk 4
      ⟨19861, 20885, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_127 :
    m7hr1_03aba_odBoxOk 4
      ⟨20885, 21909, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_128 :
    m7hr1_03aba_odBoxOk 4
      ⟨21909, 22933, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_129 :
    m7hr1_03aba_odBoxOk 4
      ⟨22933, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 4
      48 1
      3925 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 4
      48 1
      5 1 (m7hr1_03aba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_59 <|
  hr
private theorem m7hr1_03aba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 4
      48 1
      14229 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 4
      48 1
      3925 512 (m7hr1_03aba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_119 <|
  hr
private theorem m7hr1_03aba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 4
      48 1
      14229 512 m7hr1_03aba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od4_129 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr1_03aba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 4
      48 1
      5 1 m7hr1_03aba_od4_boxes = true :=
  m7hr1_03aba_od4_ok_s0 <|
  m7hr1_03aba_od4_ok_s1 <|
  m7hr1_03aba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
