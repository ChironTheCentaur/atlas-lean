/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbbbbCore

/-!
# Mixed Odd Chunk 4 for `[0.518312,0.5184]x[1.397375,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6r1_03bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03bbbbb_od4_0 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨160, 161, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_1 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_2 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_3 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨165, 167, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_4 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨167, 169, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_5 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨169, 171, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_6 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨171, 173, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_7 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨173, 175, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_8 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨175, 177, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_9 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨177, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_10 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨179, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_11 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨181, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_12 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨183, 185, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_13 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_14 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_15 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_16 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_17 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_18 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_19 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_20 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_21 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_22 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_23 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_24 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨389, 390, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_25 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_26 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨781, 782, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_27 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨782, 783, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_28 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨1566, 1567, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_29 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨1567, 1568, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_30 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3136, 3137, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_31 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6274, 6275, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_32 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6275, 6276, 1024, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_33 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6276, 6277, 1024, 48, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_34 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6277, 6278, 1024, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_35 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3139, 3140, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_36 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3140, 3141, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_37 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3141, 3143, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_38 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3143, 3145, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_39 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3145, 3149, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_40 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3149, 3153, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_41 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3153, 3157, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_42 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3157, 3165, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_43 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3165, 3173, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_44 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3173, 3181, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_45 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3181, 3189, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_46 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3189, 3205, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_47 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3205, 3221, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_48 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3221, 3237, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_49 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3237, 3253, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_50 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3253, 3269, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_51 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3269, 3285, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_52 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3285, 3317, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_53 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3317, 3349, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_54 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3349, 3381, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_55 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3381, 3413, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_56 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3413, 3445, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_57 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3445, 3477, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_58 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3477, 3509, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_59 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3509, 3541, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_60 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3541, 3573, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_61 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3573, 3637, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_62 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3637, 3701, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_63 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3701, 3765, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_64 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3765, 3829, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_65 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3829, 3893, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_66 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3893, 3957, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_67 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨3957, 4021, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_68 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4021, 4085, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_69 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4085, 4149, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_70 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4149, 4213, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_71 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4213, 4277, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_72 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4277, 4341, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_73 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4341, 4405, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_74 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4405, 4469, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_75 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4469, 4533, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_76 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4533, 4597, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_77 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4597, 4661, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_78 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4661, 4725, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_79 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4725, 4789, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_80 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4789, 4853, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_81 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4853, 4917, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_82 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4917, 4949, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_83 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4949, 4981, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_84 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨4981, 5013, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_85 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5013, 5045, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_86 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5045, 5077, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_87 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5077, 5109, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_88 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5109, 5141, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_89 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5141, 5173, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_90 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5173, 5205, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_91 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5205, 5237, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_92 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5237, 5269, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_93 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5269, 5301, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_94 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5301, 5317, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_95 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5317, 5333, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_96 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5333, 5349, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_97 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5349, 5365, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_98 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5365, 5381, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_99 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5381, 5397, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_100 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5397, 5413, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_101 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5413, 5429, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_102 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5429, 5445, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_103 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5445, 5461, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_104 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5461, 5477, 512, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_105 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5477, 5485, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_106 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5485, 5493, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_107 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5493, 5501, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_108 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5501, 5517, 512, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_109 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5517, 5533, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_110 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5533, 5549, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_111 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5549, 5565, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_112 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5565, 5581, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_113 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5581, 5597, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_114 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5597, 5613, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_115 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5613, 5629, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_116 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5629, 5645, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_117 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5645, 5677, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_118 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5677, 5709, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_119 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5709, 5741, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_120 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5741, 5773, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_121 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5773, 5805, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_122 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5805, 5837, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_123 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5837, 5869, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_124 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5869, 5901, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_125 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5901, 5933, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_126 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5933, 5997, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_127 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨5997, 6061, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_128 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6061, 6125, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_129 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6125, 6189, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_130 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6189, 6253, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_131 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6253, 6317, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_132 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6317, 6381, 512, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_133 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6381, 6445, 512, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_134 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6445, 6509, 512, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_135 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6509, 6573, 512, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_136 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6573, 6637, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_137 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6637, 6765, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_138 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6765, 6893, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_139 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨6893, 7021, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_140 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨7021, 7149, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_141 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨7149, 7277, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_142 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨7277, 7405, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_143 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨7405, 7533, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_144 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨7533, 7661, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_145 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨7661, 7789, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_146 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨7789, 7917, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_147 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨7917, 8045, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_148 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨8045, 8173, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_149 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨8173, 8301, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_150 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨8301, 8557, 512, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_151 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨8557, 8813, 512, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_152 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨8813, 9069, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_153 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨9069, 9325, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_154 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨9325, 9581, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_155 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨9581, 9837, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_156 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨9837, 10093, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_157 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨10093, 10349, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_158 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨10349, 10605, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_159 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨10605, 10861, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_160 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨10861, 11117, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_161 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨11117, 11373, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_162 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨11373, 11629, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_163 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨11629, 11885, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_164 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨11885, 12141, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_165 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨12141, 12653, 512, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_166 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨12653, 13165, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_167 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨13165, 13677, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_168 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨13677, 14189, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_169 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨14189, 14701, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_170 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨14701, 15213, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_171 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨15213, 15725, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_172 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨15725, 16237, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_173 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨16237, 16749, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_174 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨16749, 17261, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_175 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨17261, 17773, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_176 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨17773, 18285, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_177 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨18285, 18797, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_178 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨18797, 19309, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_179 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨19309, 19821, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_180 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨19821, 20333, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_181 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨20333, 21357, 512, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_182 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨21357, 22381, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_183 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨22381, 23405, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_184 :
    b6r1_03bbbbb_odBoxOk 4
      ⟨23405, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 4
      48 1
      3541 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 4
      48 1
      5 1 (b6r1_03bbbbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_59 <|
  hr
private theorem b6r1_03bbbbb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 4
      48 1
      5741 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 4
      48 1
      3541 512 (b6r1_03bbbbb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_119 <|
  hr
private theorem b6r1_03bbbbb_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 4
      48 1
      19821 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 4
      48 1
      5741 512 (b6r1_03bbbbb_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_179 <|
  hr
private theorem b6r1_03bbbbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 4
      48 1
      19821 512 b6r1_03bbbbb_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od4_184 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_03bbbbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 4
      48 1
      5 1 b6r1_03bbbbb_od4_boxes = true :=
  b6r1_03bbbbb_od4_ok_s0 <|
  b6r1_03bbbbb_od4_ok_s1 <|
  b6r1_03bbbbb_od4_ok_s2 <|
  b6r1_03bbbbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
