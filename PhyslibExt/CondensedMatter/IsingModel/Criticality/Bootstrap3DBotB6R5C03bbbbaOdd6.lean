/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.517656,0.5177]x[1.3993,1.39935]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r5c_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_03bbbba_od6_0 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_1 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_2 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_3 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_4 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_5 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_6 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_7 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_8 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_9 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨121, 122, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_10 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_11 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_12 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_13 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_14 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_15 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_16 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_17 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_18 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_19 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_20 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨505, 506, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_21 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨1012, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_22 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨1013, 1014, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_23 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_24 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_25 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨2032, 2033, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_26 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨2033, 2034, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_27 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨2034, 2035, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_28 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4070, 4071, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_29 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4071, 4072, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_30 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4072, 4073, 512, 47, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_31 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4073, 4074, 512, 47, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_32 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4074, 4075, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_33 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4075, 4077, 512, 47, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_34 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4077, 4079, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_35 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4079, 4081, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_36 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4081, 4085, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_37 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4085, 4089, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_38 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4089, 4093, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_39 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4093, 4101, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_40 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4101, 4109, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_41 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4109, 4117, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_42 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4117, 4125, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_43 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4125, 4141, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_44 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4141, 4157, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_45 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4157, 4173, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_46 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4173, 4189, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_47 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4189, 4205, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_48 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4205, 4221, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_49 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4221, 4237, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_50 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4237, 4269, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_51 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4269, 4301, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_52 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4301, 4333, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_53 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4333, 4365, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_54 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4365, 4397, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_55 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4397, 4429, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_56 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4429, 4461, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_57 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4461, 4493, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_58 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4493, 4525, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_59 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4525, 4557, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_60 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4557, 4589, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_61 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4589, 4621, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_62 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4621, 4653, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_63 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4653, 4685, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_64 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4685, 4717, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_65 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4717, 4749, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_66 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4749, 4813, 512, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_67 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4813, 4877, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_68 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4877, 4941, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_69 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨4941, 5005, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_70 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5005, 5069, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_71 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5069, 5133, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_72 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5133, 5197, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_73 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5197, 5229, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_74 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5229, 5261, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_75 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5261, 5293, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_76 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5293, 5325, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_77 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5325, 5357, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_78 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5357, 5389, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_79 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5389, 5421, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_80 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5421, 5453, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_81 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5453, 5485, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_82 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5485, 5517, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_83 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5517, 5549, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_84 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5549, 5581, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_85 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5581, 5613, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_86 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5613, 5645, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_87 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5645, 5677, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_88 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5677, 5709, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_89 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5709, 5741, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_90 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5741, 5757, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_91 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5757, 5773, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_92 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5773, 5789, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_93 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5789, 5805, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_94 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5805, 5821, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_95 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5821, 5837, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_96 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5837, 5853, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_97 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5853, 5869, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_98 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5869, 5885, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_99 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5885, 5901, 512, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_100 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5901, 5909, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_101 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5909, 5917, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_102 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5917, 5925, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_103 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5925, 5933, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_104 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5933, 5941, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_105 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5941, 5949, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_106 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5949, 5957, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_107 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5957, 5965, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_108 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5965, 5973, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_109 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5973, 5981, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_110 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5981, 5989, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_111 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5989, 5997, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_112 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨5997, 6005, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_113 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6005, 6013, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_114 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6013, 6021, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_115 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6021, 6029, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_116 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6029, 6045, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_117 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6045, 6061, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_118 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6061, 6077, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_119 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6077, 6093, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_120 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6093, 6109, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_121 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6109, 6125, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_122 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6125, 6141, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_123 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6141, 6173, 512, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_124 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6173, 6205, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_125 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6205, 6237, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_126 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6237, 6269, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_127 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6269, 6301, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_128 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6301, 6333, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_129 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6333, 6365, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_130 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6365, 6397, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_131 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6397, 6429, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_132 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6429, 6461, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_133 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6461, 6525, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_134 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6525, 6589, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_135 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6589, 6653, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_136 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6653, 6717, 512, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_137 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6717, 6781, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_138 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6781, 6845, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_139 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6845, 6909, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_140 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6909, 6973, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_141 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨6973, 7037, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_142 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨7037, 7101, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_143 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨7101, 7165, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_144 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨7165, 7293, 512, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_145 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨7293, 7421, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_146 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨7421, 7549, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_147 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨7549, 7677, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_148 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨7677, 7805, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_149 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨7805, 7933, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_150 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨7933, 8061, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_151 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨8061, 8189, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_152 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨8189, 8317, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_153 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨8317, 8445, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_154 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨8445, 8573, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_155 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨8573, 8701, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_156 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨8701, 8829, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_157 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨8829, 9085, 512, 31, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_158 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨9085, 9341, 512, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_159 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨9341, 9597, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_160 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨9597, 9853, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_161 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨9853, 10109, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_162 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨10109, 10365, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_163 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨10365, 10621, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_164 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨10621, 10877, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_165 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨10877, 11133, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_166 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨11133, 11389, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_167 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨11389, 11645, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_168 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨11645, 11901, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_169 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨11901, 12157, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_170 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨12157, 12413, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_171 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨12413, 12669, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_172 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨12669, 13181, 512, 24, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_173 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨13181, 13693, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_174 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨13693, 14205, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_175 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨14205, 14717, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_176 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨14717, 15229, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_177 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨15229, 15741, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_178 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨15741, 16253, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_179 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨16253, 16765, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_180 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨16765, 17277, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_181 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨17277, 17789, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_182 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨17789, 18301, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_183 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨18301, 18813, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_184 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨18813, 19325, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_185 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨19325, 19837, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_186 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨19837, 20349, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_187 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨20349, 20861, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_188 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨20861, 21373, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_189 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨21373, 22397, 512, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_190 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨22397, 23421, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_191 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨46842, 47997, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_192 :
    b6r5c_03bbbba_odBoxOk 6
      ⟨47997, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 6
      48 1
      4557 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 6
      48 1
      7 1 (b6r5c_03bbbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_59 <|
  hr
private theorem b6r5c_03bbbba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 6
      48 1
      6093 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 6
      48 1
      4557 512 (b6r5c_03bbbba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_119 <|
  hr
private theorem b6r5c_03bbbba_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 6
      48 1
      16765 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 6
      48 1
      6093 512 (b6r5c_03bbbba_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_179 <|
  hr
private theorem b6r5c_03bbbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 6
      48 1
      16765 512 b6r5c_03bbbba_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od6_192 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5c_03bbbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 6
      48 1
      7 1 b6r5c_03bbbba_od6_boxes = true :=
  b6r5c_03bbbba_od6_ok_s0 <|
  b6r5c_03bbbba_od6_ok_s1 <|
  b6r5c_03bbbba_od6_ok_s2 <|
  b6r5c_03bbbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
