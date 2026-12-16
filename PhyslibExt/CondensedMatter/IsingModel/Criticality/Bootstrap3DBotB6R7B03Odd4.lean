/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B03Core

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.5184]x[1.399915,1.39998]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6r7b_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_03_od4_0 :
    b6r7b_03_odBoxOk 4
      ⟨160, 161, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_1 :
    b6r7b_03_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_2 :
    b6r7b_03_odBoxOk 4
      ⟨163, 165, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_3 :
    b6r7b_03_odBoxOk 4
      ⟨165, 169, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_4 :
    b6r7b_03_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_5 :
    b6r7b_03_odBoxOk 4
      ⟨173, 177, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_6 :
    b6r7b_03_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_7 :
    b6r7b_03_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_8 :
    b6r7b_03_odBoxOk 4
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_9 :
    b6r7b_03_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_10 :
    b6r7b_03_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_11 :
    b6r7b_03_odBoxOk 4
      ⟨187, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_12 :
    b6r7b_03_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_13 :
    b6r7b_03_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_14 :
    b6r7b_03_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_15 :
    b6r7b_03_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_16 :
    b6r7b_03_odBoxOk 4
      ⟨193, 194, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_17 :
    b6r7b_03_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_18 :
    b6r7b_03_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_19 :
    b6r7b_03_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_20 :
    b6r7b_03_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_21 :
    b6r7b_03_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_22 :
    b6r7b_03_odBoxOk 4
      ⟨784, 785, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_23 :
    b6r7b_03_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_24 :
    b6r7b_03_odBoxOk 4
      ⟨1571, 1572, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_25 :
    b6r7b_03_odBoxOk 4
      ⟨1572, 1573, 256, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_26 :
    b6r7b_03_odBoxOk 4
      ⟨3146, 3147, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_27 :
    b6r7b_03_odBoxOk 4
      ⟨3147, 3149, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_28 :
    b6r7b_03_odBoxOk 4
      ⟨3149, 3151, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_29 :
    b6r7b_03_odBoxOk 4
      ⟨3151, 3155, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_30 :
    b6r7b_03_odBoxOk 4
      ⟨3155, 3159, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_31 :
    b6r7b_03_odBoxOk 4
      ⟨3159, 3163, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_32 :
    b6r7b_03_odBoxOk 4
      ⟨3163, 3171, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_33 :
    b6r7b_03_odBoxOk 4
      ⟨3171, 3179, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_34 :
    b6r7b_03_odBoxOk 4
      ⟨3179, 3187, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_35 :
    b6r7b_03_odBoxOk 4
      ⟨3187, 3203, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_36 :
    b6r7b_03_odBoxOk 4
      ⟨3203, 3219, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_37 :
    b6r7b_03_odBoxOk 4
      ⟨3219, 3235, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_38 :
    b6r7b_03_odBoxOk 4
      ⟨3235, 3251, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_39 :
    b6r7b_03_odBoxOk 4
      ⟨3251, 3267, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_40 :
    b6r7b_03_odBoxOk 4
      ⟨3267, 3299, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_41 :
    b6r7b_03_odBoxOk 4
      ⟨3299, 3331, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_42 :
    b6r7b_03_odBoxOk 4
      ⟨3331, 3363, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_43 :
    b6r7b_03_odBoxOk 4
      ⟨3363, 3395, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_44 :
    b6r7b_03_odBoxOk 4
      ⟨3395, 3427, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_45 :
    b6r7b_03_odBoxOk 4
      ⟨3427, 3459, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_46 :
    b6r7b_03_odBoxOk 4
      ⟨3459, 3491, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_47 :
    b6r7b_03_odBoxOk 4
      ⟨3491, 3555, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_48 :
    b6r7b_03_odBoxOk 4
      ⟨3555, 3619, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_49 :
    b6r7b_03_odBoxOk 4
      ⟨3619, 3683, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_50 :
    b6r7b_03_odBoxOk 4
      ⟨3683, 3747, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_51 :
    b6r7b_03_odBoxOk 4
      ⟨3747, 3811, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_52 :
    b6r7b_03_odBoxOk 4
      ⟨3811, 3875, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_53 :
    b6r7b_03_odBoxOk 4
      ⟨3875, 3939, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_54 :
    b6r7b_03_odBoxOk 4
      ⟨3939, 4003, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_55 :
    b6r7b_03_odBoxOk 4
      ⟨4003, 4067, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_56 :
    b6r7b_03_odBoxOk 4
      ⟨4067, 4131, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_57 :
    b6r7b_03_odBoxOk 4
      ⟨4131, 4195, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_58 :
    b6r7b_03_odBoxOk 4
      ⟨4195, 4259, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_59 :
    b6r7b_03_odBoxOk 4
      ⟨4259, 4323, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_60 :
    b6r7b_03_odBoxOk 4
      ⟨4323, 4387, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_61 :
    b6r7b_03_odBoxOk 4
      ⟨4387, 4451, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_62 :
    b6r7b_03_odBoxOk 4
      ⟨4451, 4515, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_63 :
    b6r7b_03_odBoxOk 4
      ⟨4515, 4579, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_64 :
    b6r7b_03_odBoxOk 4
      ⟨4579, 4643, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_65 :
    b6r7b_03_odBoxOk 4
      ⟨4643, 4707, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_66 :
    b6r7b_03_odBoxOk 4
      ⟨4707, 4771, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_67 :
    b6r7b_03_odBoxOk 4
      ⟨4771, 4835, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_68 :
    b6r7b_03_odBoxOk 4
      ⟨4835, 4899, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_69 :
    b6r7b_03_odBoxOk 4
      ⟨4899, 4963, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_70 :
    b6r7b_03_odBoxOk 4
      ⟨4963, 5027, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_71 :
    b6r7b_03_odBoxOk 4
      ⟨5027, 5091, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_72 :
    b6r7b_03_odBoxOk 4
      ⟨5091, 5155, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_73 :
    b6r7b_03_odBoxOk 4
      ⟨5155, 5219, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_74 :
    b6r7b_03_odBoxOk 4
      ⟨5219, 5251, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_75 :
    b6r7b_03_odBoxOk 4
      ⟨5251, 5283, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_76 :
    b6r7b_03_odBoxOk 4
      ⟨5283, 5315, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_77 :
    b6r7b_03_odBoxOk 4
      ⟨5315, 5347, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_78 :
    b6r7b_03_odBoxOk 4
      ⟨5347, 5379, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_79 :
    b6r7b_03_odBoxOk 4
      ⟨5379, 5411, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_80 :
    b6r7b_03_odBoxOk 4
      ⟨5411, 5443, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_81 :
    b6r7b_03_odBoxOk 4
      ⟨5443, 5475, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_82 :
    b6r7b_03_odBoxOk 4
      ⟨5475, 5507, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_83 :
    b6r7b_03_odBoxOk 4
      ⟨5507, 5539, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_84 :
    b6r7b_03_odBoxOk 4
      ⟨5539, 5571, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_85 :
    b6r7b_03_odBoxOk 4
      ⟨5571, 5603, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_86 :
    b6r7b_03_odBoxOk 4
      ⟨5603, 5635, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_87 :
    b6r7b_03_odBoxOk 4
      ⟨5635, 5667, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_88 :
    b6r7b_03_odBoxOk 4
      ⟨5667, 5699, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_89 :
    b6r7b_03_odBoxOk 4
      ⟨5699, 5731, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_90 :
    b6r7b_03_odBoxOk 4
      ⟨5731, 5763, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_91 :
    b6r7b_03_odBoxOk 4
      ⟨5763, 5795, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_92 :
    b6r7b_03_odBoxOk 4
      ⟨5795, 5827, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_93 :
    b6r7b_03_odBoxOk 4
      ⟨5827, 5859, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_94 :
    b6r7b_03_odBoxOk 4
      ⟨5859, 5891, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_95 :
    b6r7b_03_odBoxOk 4
      ⟨5891, 5955, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_96 :
    b6r7b_03_odBoxOk 4
      ⟨5955, 6019, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_97 :
    b6r7b_03_odBoxOk 4
      ⟨6019, 6083, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_98 :
    b6r7b_03_odBoxOk 4
      ⟨6083, 6147, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_99 :
    b6r7b_03_odBoxOk 4
      ⟨6147, 6211, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_100 :
    b6r7b_03_odBoxOk 4
      ⟨6211, 6275, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_101 :
    b6r7b_03_odBoxOk 4
      ⟨6275, 6339, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_102 :
    b6r7b_03_odBoxOk 4
      ⟨6339, 6403, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_103 :
    b6r7b_03_odBoxOk 4
      ⟨6403, 6467, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_104 :
    b6r7b_03_odBoxOk 4
      ⟨6467, 6595, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_105 :
    b6r7b_03_odBoxOk 4
      ⟨6595, 6723, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_106 :
    b6r7b_03_odBoxOk 4
      ⟨6723, 6851, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_107 :
    b6r7b_03_odBoxOk 4
      ⟨6851, 6979, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_108 :
    b6r7b_03_odBoxOk 4
      ⟨6979, 7107, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_109 :
    b6r7b_03_odBoxOk 4
      ⟨7107, 7235, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_110 :
    b6r7b_03_odBoxOk 4
      ⟨7235, 7363, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_111 :
    b6r7b_03_odBoxOk 4
      ⟨7363, 7491, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_112 :
    b6r7b_03_odBoxOk 4
      ⟨7491, 7619, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_113 :
    b6r7b_03_odBoxOk 4
      ⟨7619, 7747, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_114 :
    b6r7b_03_odBoxOk 4
      ⟨7747, 7875, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_115 :
    b6r7b_03_odBoxOk 4
      ⟨7875, 8131, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_116 :
    b6r7b_03_odBoxOk 4
      ⟨8131, 8387, 512, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_117 :
    b6r7b_03_odBoxOk 4
      ⟨8387, 8643, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_118 :
    b6r7b_03_odBoxOk 4
      ⟨8643, 8899, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_119 :
    b6r7b_03_odBoxOk 4
      ⟨8899, 9155, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_120 :
    b6r7b_03_odBoxOk 4
      ⟨9155, 9411, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_121 :
    b6r7b_03_odBoxOk 4
      ⟨9411, 9667, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_122 :
    b6r7b_03_odBoxOk 4
      ⟨9667, 9923, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_123 :
    b6r7b_03_odBoxOk 4
      ⟨9923, 10179, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_124 :
    b6r7b_03_odBoxOk 4
      ⟨10179, 10435, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_125 :
    b6r7b_03_odBoxOk 4
      ⟨10435, 10691, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_126 :
    b6r7b_03_odBoxOk 4
      ⟨10691, 10947, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_127 :
    b6r7b_03_odBoxOk 4
      ⟨10947, 11459, 512, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_128 :
    b6r7b_03_odBoxOk 4
      ⟨11459, 11971, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_129 :
    b6r7b_03_odBoxOk 4
      ⟨11971, 12483, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_130 :
    b6r7b_03_odBoxOk 4
      ⟨12483, 12995, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_131 :
    b6r7b_03_odBoxOk 4
      ⟨12995, 13507, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_132 :
    b6r7b_03_odBoxOk 4
      ⟨13507, 14019, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_133 :
    b6r7b_03_odBoxOk 4
      ⟨14019, 14531, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_134 :
    b6r7b_03_odBoxOk 4
      ⟨14531, 15043, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_135 :
    b6r7b_03_odBoxOk 4
      ⟨15043, 15555, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_136 :
    b6r7b_03_odBoxOk 4
      ⟨15555, 16067, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_137 :
    b6r7b_03_odBoxOk 4
      ⟨16067, 16579, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_138 :
    b6r7b_03_odBoxOk 4
      ⟨16579, 17091, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_139 :
    b6r7b_03_odBoxOk 4
      ⟨17091, 17603, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_140 :
    b6r7b_03_odBoxOk 4
      ⟨17603, 18115, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_141 :
    b6r7b_03_odBoxOk 4
      ⟨18115, 19139, 512, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_142 :
    b6r7b_03_odBoxOk 4
      ⟨19139, 20163, 512, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_143 :
    b6r7b_03_odBoxOk 4
      ⟨20163, 21187, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_144 :
    b6r7b_03_odBoxOk 4
      ⟨21187, 22211, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_145 :
    b6r7b_03_odBoxOk 4
      ⟨22211, 23235, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_146 :
    b6r7b_03_odBoxOk 4
      ⟨23235, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 4
      48 1
      4323 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 4
      48 1
      5 1 (b6r7b_03_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_59 <|
  hr
private theorem b6r7b_03_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 4
      48 1
      9155 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 4
      48 1
      4323 512 (b6r7b_03_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_119 <|
  hr
private theorem b6r7b_03_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 4
      48 1
      9155 512 b6r7b_03_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od4_146 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r7b_03_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 4
      48 1
      5 1 b6r7b_03_od4_boxes = true :=
  b6r7b_03_od4_ok_s0 <|
  b6r7b_03_od4_ok_s1 <|
  b6r7b_03_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
