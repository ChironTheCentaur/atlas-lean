/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103bbCore

/-!
# Mixed Odd Chunk 4 for `[0.518225,0.5184]x[1.394,1.3945]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6p1_03bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1_03bb_od4_0 :
    b6p1_03bb_odBoxOk 4
      ⟨320, 321, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_1 :
    b6p1_03bb_odBoxOk 4
      ⟨321, 323, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_2 :
    b6p1_03bb_odBoxOk 4
      ⟨323, 327, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_3 :
    b6p1_03bb_odBoxOk 4
      ⟨327, 331, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_4 :
    b6p1_03bb_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_5 :
    b6p1_03bb_odBoxOk 4
      ⟨339, 347, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_6 :
    b6p1_03bb_odBoxOk 4
      ⟨347, 355, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_7 :
    b6p1_03bb_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_8 :
    b6p1_03bb_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_9 :
    b6p1_03bb_odBoxOk 4
      ⟨363, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_10 :
    b6p1_03bb_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_11 :
    b6p1_03bb_odBoxOk 4
      ⟨371, 375, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_12 :
    b6p1_03bb_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_13 :
    b6p1_03bb_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_14 :
    b6p1_03bb_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_15 :
    b6p1_03bb_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_16 :
    b6p1_03bb_odBoxOk 4
      ⟨383, 385, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_17 :
    b6p1_03bb_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_18 :
    b6p1_03bb_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_19 :
    b6p1_03bb_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_20 :
    b6p1_03bb_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_21 :
    b6p1_03bb_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_22 :
    b6p1_03bb_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_23 :
    b6p1_03bb_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_24 :
    b6p1_03bb_odBoxOk 4
      ⟨783, 784, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_25 :
    b6p1_03bb_odBoxOk 4
      ⟨1568, 1569, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_26 :
    b6p1_03bb_odBoxOk 4
      ⟨3138, 3139, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_27 :
    b6p1_03bb_odBoxOk 4
      ⟨3139, 3140, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_28 :
    b6p1_03bb_odBoxOk 4
      ⟨3140, 3141, 512, 48, 19, 2, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_29 :
    b6p1_03bb_odBoxOk 4
      ⟨3141, 3142, 512, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_30 :
    b6p1_03bb_odBoxOk 4
      ⟨3142, 3143, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_31 :
    b6p1_03bb_odBoxOk 4
      ⟨3143, 3145, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_32 :
    b6p1_03bb_odBoxOk 4
      ⟨3145, 3147, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_33 :
    b6p1_03bb_odBoxOk 4
      ⟨3147, 3151, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_34 :
    b6p1_03bb_odBoxOk 4
      ⟨3151, 3155, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_35 :
    b6p1_03bb_odBoxOk 4
      ⟨3155, 3163, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_36 :
    b6p1_03bb_odBoxOk 4
      ⟨3163, 3171, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_37 :
    b6p1_03bb_odBoxOk 4
      ⟨3171, 3179, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_38 :
    b6p1_03bb_odBoxOk 4
      ⟨3179, 3195, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_39 :
    b6p1_03bb_odBoxOk 4
      ⟨3195, 3211, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_40 :
    b6p1_03bb_odBoxOk 4
      ⟨3211, 3227, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_41 :
    b6p1_03bb_odBoxOk 4
      ⟨3227, 3243, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_42 :
    b6p1_03bb_odBoxOk 4
      ⟨3243, 3259, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_43 :
    b6p1_03bb_odBoxOk 4
      ⟨3259, 3291, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_44 :
    b6p1_03bb_odBoxOk 4
      ⟨3291, 3323, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_45 :
    b6p1_03bb_odBoxOk 4
      ⟨3323, 3355, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_46 :
    b6p1_03bb_odBoxOk 4
      ⟨3355, 3387, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_47 :
    b6p1_03bb_odBoxOk 4
      ⟨3387, 3419, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_48 :
    b6p1_03bb_odBoxOk 4
      ⟨3419, 3451, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_49 :
    b6p1_03bb_odBoxOk 4
      ⟨3451, 3483, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_50 :
    b6p1_03bb_odBoxOk 4
      ⟨3483, 3547, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_51 :
    b6p1_03bb_odBoxOk 4
      ⟨3547, 3611, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_52 :
    b6p1_03bb_odBoxOk 4
      ⟨3611, 3675, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_53 :
    b6p1_03bb_odBoxOk 4
      ⟨3675, 3739, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_54 :
    b6p1_03bb_odBoxOk 4
      ⟨3739, 3803, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_55 :
    b6p1_03bb_odBoxOk 4
      ⟨3803, 3867, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_56 :
    b6p1_03bb_odBoxOk 4
      ⟨3867, 3931, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_57 :
    b6p1_03bb_odBoxOk 4
      ⟨3931, 3995, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_58 :
    b6p1_03bb_odBoxOk 4
      ⟨3995, 4059, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_59 :
    b6p1_03bb_odBoxOk 4
      ⟨4059, 4123, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_60 :
    b6p1_03bb_odBoxOk 4
      ⟨4123, 4187, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_61 :
    b6p1_03bb_odBoxOk 4
      ⟨4187, 4251, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_62 :
    b6p1_03bb_odBoxOk 4
      ⟨4251, 4315, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_63 :
    b6p1_03bb_odBoxOk 4
      ⟨4315, 4379, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_64 :
    b6p1_03bb_odBoxOk 4
      ⟨4379, 4443, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_65 :
    b6p1_03bb_odBoxOk 4
      ⟨4443, 4507, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_66 :
    b6p1_03bb_odBoxOk 4
      ⟨4507, 4571, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_67 :
    b6p1_03bb_odBoxOk 4
      ⟨4571, 4635, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_68 :
    b6p1_03bb_odBoxOk 4
      ⟨4635, 4699, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_69 :
    b6p1_03bb_odBoxOk 4
      ⟨4699, 4763, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_70 :
    b6p1_03bb_odBoxOk 4
      ⟨4763, 4827, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_71 :
    b6p1_03bb_odBoxOk 4
      ⟨4827, 4891, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_72 :
    b6p1_03bb_odBoxOk 4
      ⟨4891, 4955, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_73 :
    b6p1_03bb_odBoxOk 4
      ⟨4955, 5019, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_74 :
    b6p1_03bb_odBoxOk 4
      ⟨5019, 5083, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_75 :
    b6p1_03bb_odBoxOk 4
      ⟨5083, 5147, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_76 :
    b6p1_03bb_odBoxOk 4
      ⟨5147, 5211, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_77 :
    b6p1_03bb_odBoxOk 4
      ⟨5211, 5243, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_78 :
    b6p1_03bb_odBoxOk 4
      ⟨5243, 5275, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_79 :
    b6p1_03bb_odBoxOk 4
      ⟨5275, 5307, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_80 :
    b6p1_03bb_odBoxOk 4
      ⟨5307, 5339, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_81 :
    b6p1_03bb_odBoxOk 4
      ⟨5339, 5371, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_82 :
    b6p1_03bb_odBoxOk 4
      ⟨5371, 5403, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_83 :
    b6p1_03bb_odBoxOk 4
      ⟨5403, 5435, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_84 :
    b6p1_03bb_odBoxOk 4
      ⟨5435, 5467, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_85 :
    b6p1_03bb_odBoxOk 4
      ⟨5467, 5499, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_86 :
    b6p1_03bb_odBoxOk 4
      ⟨5499, 5531, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_87 :
    b6p1_03bb_odBoxOk 4
      ⟨5531, 5563, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_88 :
    b6p1_03bb_odBoxOk 4
      ⟨5563, 5595, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_89 :
    b6p1_03bb_odBoxOk 4
      ⟨5595, 5627, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_90 :
    b6p1_03bb_odBoxOk 4
      ⟨5627, 5659, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_91 :
    b6p1_03bb_odBoxOk 4
      ⟨5659, 5691, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_92 :
    b6p1_03bb_odBoxOk 4
      ⟨5691, 5723, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_93 :
    b6p1_03bb_odBoxOk 4
      ⟨5723, 5755, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_94 :
    b6p1_03bb_odBoxOk 4
      ⟨5755, 5787, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_95 :
    b6p1_03bb_odBoxOk 4
      ⟨5787, 5819, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_96 :
    b6p1_03bb_odBoxOk 4
      ⟨5819, 5851, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_97 :
    b6p1_03bb_odBoxOk 4
      ⟨5851, 5883, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_98 :
    b6p1_03bb_odBoxOk 4
      ⟨5883, 5947, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_99 :
    b6p1_03bb_odBoxOk 4
      ⟨5947, 6011, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_100 :
    b6p1_03bb_odBoxOk 4
      ⟨6011, 6075, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_101 :
    b6p1_03bb_odBoxOk 4
      ⟨6075, 6139, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_102 :
    b6p1_03bb_odBoxOk 4
      ⟨6139, 6203, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_103 :
    b6p1_03bb_odBoxOk 4
      ⟨6203, 6267, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_104 :
    b6p1_03bb_odBoxOk 4
      ⟨6267, 6331, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_105 :
    b6p1_03bb_odBoxOk 4
      ⟨6331, 6395, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_106 :
    b6p1_03bb_odBoxOk 4
      ⟨6395, 6459, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_107 :
    b6p1_03bb_odBoxOk 4
      ⟨6459, 6587, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_108 :
    b6p1_03bb_odBoxOk 4
      ⟨6587, 6715, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_109 :
    b6p1_03bb_odBoxOk 4
      ⟨6715, 6843, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_110 :
    b6p1_03bb_odBoxOk 4
      ⟨6843, 6971, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_111 :
    b6p1_03bb_odBoxOk 4
      ⟨6971, 7099, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_112 :
    b6p1_03bb_odBoxOk 4
      ⟨7099, 7227, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_113 :
    b6p1_03bb_odBoxOk 4
      ⟨7227, 7355, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_114 :
    b6p1_03bb_odBoxOk 4
      ⟨7355, 7483, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_115 :
    b6p1_03bb_odBoxOk 4
      ⟨7483, 7611, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_116 :
    b6p1_03bb_odBoxOk 4
      ⟨7611, 7739, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_117 :
    b6p1_03bb_odBoxOk 4
      ⟨7739, 7867, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_118 :
    b6p1_03bb_odBoxOk 4
      ⟨7867, 8123, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_119 :
    b6p1_03bb_odBoxOk 4
      ⟨8123, 8379, 512, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_120 :
    b6p1_03bb_odBoxOk 4
      ⟨8379, 8635, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_121 :
    b6p1_03bb_odBoxOk 4
      ⟨8635, 8891, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_122 :
    b6p1_03bb_odBoxOk 4
      ⟨8891, 9147, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_123 :
    b6p1_03bb_odBoxOk 4
      ⟨9147, 9403, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_124 :
    b6p1_03bb_odBoxOk 4
      ⟨9403, 9659, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_125 :
    b6p1_03bb_odBoxOk 4
      ⟨9659, 9915, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_126 :
    b6p1_03bb_odBoxOk 4
      ⟨9915, 10171, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_127 :
    b6p1_03bb_odBoxOk 4
      ⟨10171, 10427, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_128 :
    b6p1_03bb_odBoxOk 4
      ⟨10427, 10683, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_129 :
    b6p1_03bb_odBoxOk 4
      ⟨10683, 10939, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_130 :
    b6p1_03bb_odBoxOk 4
      ⟨10939, 11195, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_131 :
    b6p1_03bb_odBoxOk 4
      ⟨11195, 11707, 512, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_132 :
    b6p1_03bb_odBoxOk 4
      ⟨11707, 12219, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_133 :
    b6p1_03bb_odBoxOk 4
      ⟨12219, 12731, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_134 :
    b6p1_03bb_odBoxOk 4
      ⟨12731, 13243, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_135 :
    b6p1_03bb_odBoxOk 4
      ⟨13243, 13755, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_136 :
    b6p1_03bb_odBoxOk 4
      ⟨13755, 14267, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_137 :
    b6p1_03bb_odBoxOk 4
      ⟨14267, 14779, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_138 :
    b6p1_03bb_odBoxOk 4
      ⟨14779, 15291, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_139 :
    b6p1_03bb_odBoxOk 4
      ⟨15291, 15803, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_140 :
    b6p1_03bb_odBoxOk 4
      ⟨15803, 16315, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_141 :
    b6p1_03bb_odBoxOk 4
      ⟨16315, 16827, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_142 :
    b6p1_03bb_odBoxOk 4
      ⟨16827, 17339, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_143 :
    b6p1_03bb_odBoxOk 4
      ⟨17339, 17851, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_144 :
    b6p1_03bb_odBoxOk 4
      ⟨17851, 18363, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_145 :
    b6p1_03bb_odBoxOk 4
      ⟨18363, 19387, 512, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_146 :
    b6p1_03bb_odBoxOk 4
      ⟨19387, 20411, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_147 :
    b6p1_03bb_odBoxOk 4
      ⟨20411, 21435, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_148 :
    b6p1_03bb_odBoxOk 4
      ⟨21435, 22459, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_149 :
    b6p1_03bb_odBoxOk 4
      ⟨22459, 23483, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_150 :
    b6p1_03bb_odBoxOk 4
      ⟨23483, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_pPos b6p1_03bb_pNeg b6p1_03bb_pPosCol b6p1_03bb_pNegCol
      20729 20736 55760 55780 40000 4
      48 1
      4123 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_pPos b6p1_03bb_pNeg b6p1_03bb_pPosCol b6p1_03bb_pNegCol
      20729 20736 55760 55780 40000 4
      48 1
      5 1 (b6p1_03bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_59 <|
  hr
private theorem b6p1_03bb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_pPos b6p1_03bb_pNeg b6p1_03bb_pPosCol b6p1_03bb_pNegCol
      20729 20736 55760 55780 40000 4
      48 1
      8379 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_pPos b6p1_03bb_pNeg b6p1_03bb_pPosCol b6p1_03bb_pNegCol
      20729 20736 55760 55780 40000 4
      48 1
      4123 512 (b6p1_03bb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_119 <|
  hr
private theorem b6p1_03bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_pPos b6p1_03bb_pNeg b6p1_03bb_pPosCol b6p1_03bb_pNegCol
      20729 20736 55760 55780 40000 4
      48 1
      8379 512 b6p1_03bb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od4_150 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6p1_03bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_pPos b6p1_03bb_pNeg b6p1_03bb_pPosCol b6p1_03bb_pNegCol
      20729 20736 55760 55780 40000 4
      48 1
      5 1 b6p1_03bb_od4_boxes = true :=
  b6p1_03bb_od4_ok_s0 <|
  b6p1_03bb_od4_ok_s1 <|
  b6p1_03bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
