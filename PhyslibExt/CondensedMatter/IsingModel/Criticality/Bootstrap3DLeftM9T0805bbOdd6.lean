/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805bbCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.517]x[1.3985,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t08_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_05bb_od6_0 :
    m9t08_05bb_odBoxOk 6
      ⟨112, 113, 16, 53, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_1 :
    m9t08_05bb_odBoxOk 6
      ⟨113, 114, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_2 :
    m9t08_05bb_odBoxOk 6
      ⟨114, 115, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_3 :
    m9t08_05bb_odBoxOk 6
      ⟨115, 116, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_4 :
    m9t08_05bb_odBoxOk 6
      ⟨116, 117, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_5 :
    m9t08_05bb_odBoxOk 6
      ⟨117, 118, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_6 :
    m9t08_05bb_odBoxOk 6
      ⟨118, 119, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_7 :
    m9t08_05bb_odBoxOk 6
      ⟨119, 120, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_8 :
    m9t08_05bb_odBoxOk 6
      ⟨240, 241, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_9 :
    m9t08_05bb_odBoxOk 6
      ⟨241, 242, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_10 :
    m9t08_05bb_odBoxOk 6
      ⟨242, 243, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_11 :
    m9t08_05bb_odBoxOk 6
      ⟨243, 244, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_12 :
    m9t08_05bb_odBoxOk 6
      ⟨244, 245, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_13 :
    m9t08_05bb_odBoxOk 6
      ⟨245, 246, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_14 :
    m9t08_05bb_odBoxOk 6
      ⟨246, 247, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_15 :
    m9t08_05bb_odBoxOk 6
      ⟨247, 248, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_16 :
    m9t08_05bb_odBoxOk 6
      ⟨248, 249, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_17 :
    m9t08_05bb_odBoxOk 6
      ⟨249, 250, 32, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_18 :
    m9t08_05bb_odBoxOk 6
      ⟨250, 251, 32, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_19 :
    m9t08_05bb_odBoxOk 6
      ⟨502, 503, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_20 :
    m9t08_05bb_odBoxOk 6
      ⟨503, 504, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_21 :
    m9t08_05bb_odBoxOk 6
      ⟨504, 505, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_22 :
    m9t08_05bb_odBoxOk 6
      ⟨505, 506, 64, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_23 :
    m9t08_05bb_odBoxOk 6
      ⟨506, 507, 64, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_24 :
    m9t08_05bb_odBoxOk 6
      ⟨1014, 1015, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_25 :
    m9t08_05bb_odBoxOk 6
      ⟨1015, 1016, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_26 :
    m9t08_05bb_odBoxOk 6
      ⟨1016, 1017, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_27 :
    m9t08_05bb_odBoxOk 6
      ⟨2034, 2035, 256, 59, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_28 :
    m9t08_05bb_odBoxOk 6
      ⟨2035, 2036, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_29 :
    m9t08_05bb_odBoxOk 6
      ⟨2036, 2037, 256, 59, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_30 :
    m9t08_05bb_odBoxOk 6
      ⟨2037, 2038, 256, 59, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_31 :
    m9t08_05bb_odBoxOk 6
      ⟨4076, 4077, 512, 59, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_32 :
    m9t08_05bb_odBoxOk 6
      ⟨4077, 4078, 512, 59, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_33 :
    m9t08_05bb_odBoxOk 6
      ⟨4078, 4079, 512, 59, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_34 :
    m9t08_05bb_odBoxOk 6
      ⟨4079, 4080, 512, 59, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_35 :
    m9t08_05bb_odBoxOk 6
      ⟨4080, 4081, 512, 59, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_36 :
    m9t08_05bb_odBoxOk 6
      ⟨4081, 4083, 512, 59, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_37 :
    m9t08_05bb_odBoxOk 6
      ⟨4083, 4085, 512, 59, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_38 :
    m9t08_05bb_odBoxOk 6
      ⟨4085, 4087, 512, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_39 :
    m9t08_05bb_odBoxOk 6
      ⟨4087, 4091, 512, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_40 :
    m9t08_05bb_odBoxOk 6
      ⟨4091, 4095, 512, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_41 :
    m9t08_05bb_odBoxOk 6
      ⟨4095, 4099, 512, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_42 :
    m9t08_05bb_odBoxOk 6
      ⟨4099, 4103, 512, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_43 :
    m9t08_05bb_odBoxOk 6
      ⟨4103, 4111, 512, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_44 :
    m9t08_05bb_odBoxOk 6
      ⟨4111, 4119, 512, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_45 :
    m9t08_05bb_odBoxOk 6
      ⟨4119, 4127, 512, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_46 :
    m9t08_05bb_odBoxOk 6
      ⟨4127, 4135, 512, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_47 :
    m9t08_05bb_odBoxOk 6
      ⟨4135, 4143, 512, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_48 :
    m9t08_05bb_odBoxOk 6
      ⟨4143, 4159, 512, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_49 :
    m9t08_05bb_odBoxOk 6
      ⟨4159, 4175, 512, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_50 :
    m9t08_05bb_odBoxOk 6
      ⟨4175, 4191, 512, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_51 :
    m9t08_05bb_odBoxOk 6
      ⟨4191, 4207, 512, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_52 :
    m9t08_05bb_odBoxOk 6
      ⟨4207, 4223, 512, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_53 :
    m9t08_05bb_odBoxOk 6
      ⟨4223, 4239, 512, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_54 :
    m9t08_05bb_odBoxOk 6
      ⟨4239, 4255, 512, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_55 :
    m9t08_05bb_odBoxOk 6
      ⟨4255, 4271, 512, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_56 :
    m9t08_05bb_odBoxOk 6
      ⟨4271, 4303, 512, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_57 :
    m9t08_05bb_odBoxOk 6
      ⟨4303, 4335, 512, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_58 :
    m9t08_05bb_odBoxOk 6
      ⟨4335, 4367, 512, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_59 :
    m9t08_05bb_odBoxOk 6
      ⟨4367, 4399, 512, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_60 :
    m9t08_05bb_odBoxOk 6
      ⟨4399, 4431, 512, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_61 :
    m9t08_05bb_odBoxOk 6
      ⟨4431, 4463, 512, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_62 :
    m9t08_05bb_odBoxOk 6
      ⟨4463, 4495, 512, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_63 :
    m9t08_05bb_odBoxOk 6
      ⟨4495, 4527, 512, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_64 :
    m9t08_05bb_odBoxOk 6
      ⟨4527, 4559, 512, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_65 :
    m9t08_05bb_odBoxOk 6
      ⟨4559, 4591, 512, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_66 :
    m9t08_05bb_odBoxOk 6
      ⟨4591, 4623, 512, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_67 :
    m9t08_05bb_odBoxOk 6
      ⟨4623, 4655, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_68 :
    m9t08_05bb_odBoxOk 6
      ⟨4655, 4687, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_69 :
    m9t08_05bb_odBoxOk 6
      ⟨4687, 4719, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_70 :
    m9t08_05bb_odBoxOk 6
      ⟨4719, 4751, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_71 :
    m9t08_05bb_odBoxOk 6
      ⟨4751, 4783, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_72 :
    m9t08_05bb_odBoxOk 6
      ⟨4783, 4815, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_73 :
    m9t08_05bb_odBoxOk 6
      ⟨4815, 4847, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_74 :
    m9t08_05bb_odBoxOk 6
      ⟨4847, 4879, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_75 :
    m9t08_05bb_odBoxOk 6
      ⟨4879, 4911, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_76 :
    m9t08_05bb_odBoxOk 6
      ⟨4911, 4943, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_77 :
    m9t08_05bb_odBoxOk 6
      ⟨4943, 4975, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_78 :
    m9t08_05bb_odBoxOk 6
      ⟨4975, 5007, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_79 :
    m9t08_05bb_odBoxOk 6
      ⟨5007, 5039, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_80 :
    m9t08_05bb_odBoxOk 6
      ⟨5039, 5071, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_81 :
    m9t08_05bb_odBoxOk 6
      ⟨5071, 5103, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_82 :
    m9t08_05bb_odBoxOk 6
      ⟨5103, 5135, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_83 :
    m9t08_05bb_odBoxOk 6
      ⟨5135, 5167, 512, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_84 :
    m9t08_05bb_odBoxOk 6
      ⟨5167, 5199, 512, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_85 :
    m9t08_05bb_odBoxOk 6
      ⟨5199, 5231, 512, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_86 :
    m9t08_05bb_odBoxOk 6
      ⟨5231, 5263, 512, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_87 :
    m9t08_05bb_odBoxOk 6
      ⟨5263, 5295, 512, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_88 :
    m9t08_05bb_odBoxOk 6
      ⟨5295, 5327, 512, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_89 :
    m9t08_05bb_odBoxOk 6
      ⟨5327, 5359, 512, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_90 :
    m9t08_05bb_odBoxOk 6
      ⟨5359, 5391, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_91 :
    m9t08_05bb_odBoxOk 6
      ⟨5391, 5423, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_92 :
    m9t08_05bb_odBoxOk 6
      ⟨5423, 5455, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_93 :
    m9t08_05bb_odBoxOk 6
      ⟨5455, 5487, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_94 :
    m9t08_05bb_odBoxOk 6
      ⟨5487, 5519, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_95 :
    m9t08_05bb_odBoxOk 6
      ⟨5519, 5551, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_96 :
    m9t08_05bb_odBoxOk 6
      ⟨5551, 5583, 512, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_97 :
    m9t08_05bb_odBoxOk 6
      ⟨5583, 5599, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_98 :
    m9t08_05bb_odBoxOk 6
      ⟨5599, 5615, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_99 :
    m9t08_05bb_odBoxOk 6
      ⟨5615, 5631, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_100 :
    m9t08_05bb_odBoxOk 6
      ⟨5631, 5647, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_101 :
    m9t08_05bb_odBoxOk 6
      ⟨5647, 5663, 512, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_102 :
    m9t08_05bb_odBoxOk 6
      ⟨5663, 5679, 512, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_103 :
    m9t08_05bb_odBoxOk 6
      ⟨5679, 5695, 512, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_104 :
    m9t08_05bb_odBoxOk 6
      ⟨5695, 5711, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_105 :
    m9t08_05bb_odBoxOk 6
      ⟨5711, 5727, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_106 :
    m9t08_05bb_odBoxOk 6
      ⟨5727, 5743, 512, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_107 :
    m9t08_05bb_odBoxOk 6
      ⟨5743, 5759, 512, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_108 :
    m9t08_05bb_odBoxOk 6
      ⟨5759, 5767, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_109 :
    m9t08_05bb_odBoxOk 6
      ⟨5767, 5775, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_110 :
    m9t08_05bb_odBoxOk 6
      ⟨5775, 5783, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_111 :
    m9t08_05bb_odBoxOk 6
      ⟨5783, 5791, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_112 :
    m9t08_05bb_odBoxOk 6
      ⟨5791, 5799, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_113 :
    m9t08_05bb_odBoxOk 6
      ⟨5799, 5807, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_114 :
    m9t08_05bb_odBoxOk 6
      ⟨5807, 5815, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_115 :
    m9t08_05bb_odBoxOk 6
      ⟨5815, 5823, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_116 :
    m9t08_05bb_odBoxOk 6
      ⟨5823, 5831, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_117 :
    m9t08_05bb_odBoxOk 6
      ⟨5831, 5839, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_118 :
    m9t08_05bb_odBoxOk 6
      ⟨5839, 5847, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_119 :
    m9t08_05bb_odBoxOk 6
      ⟨5847, 5855, 512, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_120 :
    m9t08_05bb_odBoxOk 6
      ⟨5855, 5871, 512, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_121 :
    m9t08_05bb_odBoxOk 6
      ⟨5871, 5887, 512, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_122 :
    m9t08_05bb_odBoxOk 6
      ⟨5887, 5903, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_123 :
    m9t08_05bb_odBoxOk 6
      ⟨5903, 5919, 512, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_124 :
    m9t08_05bb_odBoxOk 6
      ⟨5919, 5935, 512, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_125 :
    m9t08_05bb_odBoxOk 6
      ⟨5935, 5951, 512, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_126 :
    m9t08_05bb_odBoxOk 6
      ⟨5951, 5967, 512, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_127 :
    m9t08_05bb_odBoxOk 6
      ⟨5967, 5983, 512, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_128 :
    m9t08_05bb_odBoxOk 6
      ⟨5983, 5999, 512, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_129 :
    m9t08_05bb_odBoxOk 6
      ⟨5999, 6031, 512, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_130 :
    m9t08_05bb_odBoxOk 6
      ⟨6031, 6063, 512, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_131 :
    m9t08_05bb_odBoxOk 6
      ⟨6063, 6095, 512, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_132 :
    m9t08_05bb_odBoxOk 6
      ⟨6095, 6127, 512, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_133 :
    m9t08_05bb_odBoxOk 6
      ⟨6127, 6159, 512, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_134 :
    m9t08_05bb_odBoxOk 6
      ⟨6159, 6191, 512, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_135 :
    m9t08_05bb_odBoxOk 6
      ⟨6191, 6223, 512, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_136 :
    m9t08_05bb_odBoxOk 6
      ⟨6223, 6255, 512, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_137 :
    m9t08_05bb_odBoxOk 6
      ⟨6255, 6287, 512, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_138 :
    m9t08_05bb_odBoxOk 6
      ⟨6287, 6319, 512, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_139 :
    m9t08_05bb_odBoxOk 6
      ⟨6319, 6383, 512, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_140 :
    m9t08_05bb_odBoxOk 6
      ⟨6383, 6447, 512, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_141 :
    m9t08_05bb_odBoxOk 6
      ⟨6447, 6511, 512, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_142 :
    m9t08_05bb_odBoxOk 6
      ⟨6511, 6575, 512, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_143 :
    m9t08_05bb_odBoxOk 6
      ⟨6575, 6639, 512, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_144 :
    m9t08_05bb_odBoxOk 6
      ⟨6639, 6703, 512, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_145 :
    m9t08_05bb_odBoxOk 6
      ⟨6703, 6767, 512, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_146 :
    m9t08_05bb_odBoxOk 6
      ⟨6767, 6831, 512, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_147 :
    m9t08_05bb_odBoxOk 6
      ⟨6831, 6895, 512, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_148 :
    m9t08_05bb_odBoxOk 6
      ⟨6895, 6959, 512, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_149 :
    m9t08_05bb_odBoxOk 6
      ⟨6959, 7023, 512, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_150 :
    m9t08_05bb_odBoxOk 6
      ⟨7023, 7087, 512, 47, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_151 :
    m9t08_05bb_odBoxOk 6
      ⟨7087, 7215, 512, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_152 :
    m9t08_05bb_odBoxOk 6
      ⟨7215, 7343, 512, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_153 :
    m9t08_05bb_odBoxOk 6
      ⟨7343, 7471, 512, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_154 :
    m9t08_05bb_odBoxOk 6
      ⟨7471, 7599, 512, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_155 :
    m9t08_05bb_odBoxOk 6
      ⟨7599, 7727, 512, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_156 :
    m9t08_05bb_odBoxOk 6
      ⟨7727, 7855, 512, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_157 :
    m9t08_05bb_odBoxOk 6
      ⟨7855, 7983, 512, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_158 :
    m9t08_05bb_odBoxOk 6
      ⟨7983, 8111, 512, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_159 :
    m9t08_05bb_odBoxOk 6
      ⟨8111, 8239, 512, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_160 :
    m9t08_05bb_odBoxOk 6
      ⟨8239, 8367, 512, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_161 :
    m9t08_05bb_odBoxOk 6
      ⟨8367, 8495, 512, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_162 :
    m9t08_05bb_odBoxOk 6
      ⟨8495, 8623, 512, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_163 :
    m9t08_05bb_odBoxOk 6
      ⟨8623, 8751, 512, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_164 :
    m9t08_05bb_odBoxOk 6
      ⟨8751, 9007, 512, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_165 :
    m9t08_05bb_odBoxOk 6
      ⟨9007, 9263, 512, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_166 :
    m9t08_05bb_odBoxOk 6
      ⟨9263, 9519, 512, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_167 :
    m9t08_05bb_odBoxOk 6
      ⟨9519, 9775, 512, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_168 :
    m9t08_05bb_odBoxOk 6
      ⟨9775, 10031, 512, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_169 :
    m9t08_05bb_odBoxOk 6
      ⟨10031, 10287, 512, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_170 :
    m9t08_05bb_odBoxOk 6
      ⟨10287, 10543, 512, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_171 :
    m9t08_05bb_odBoxOk 6
      ⟨10543, 10799, 512, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_172 :
    m9t08_05bb_odBoxOk 6
      ⟨10799, 11055, 512, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_173 :
    m9t08_05bb_odBoxOk 6
      ⟨11055, 11311, 512, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_174 :
    m9t08_05bb_odBoxOk 6
      ⟨11311, 11567, 512, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_175 :
    m9t08_05bb_odBoxOk 6
      ⟨11567, 11823, 512, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_176 :
    m9t08_05bb_odBoxOk 6
      ⟨11823, 12079, 512, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_177 :
    m9t08_05bb_odBoxOk 6
      ⟨12079, 12335, 512, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_178 :
    m9t08_05bb_odBoxOk 6
      ⟨12335, 12591, 512, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_179 :
    m9t08_05bb_odBoxOk 6
      ⟨12591, 13103, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_180 :
    m9t08_05bb_odBoxOk 6
      ⟨13103, 13615, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_181 :
    m9t08_05bb_odBoxOk 6
      ⟨13615, 14127, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_182 :
    m9t08_05bb_odBoxOk 6
      ⟨14127, 14639, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_183 :
    m9t08_05bb_odBoxOk 6
      ⟨14639, 15151, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_184 :
    m9t08_05bb_odBoxOk 6
      ⟨15151, 15663, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_185 :
    m9t08_05bb_odBoxOk 6
      ⟨15663, 16175, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_186 :
    m9t08_05bb_odBoxOk 6
      ⟨16175, 16687, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_187 :
    m9t08_05bb_odBoxOk 6
      ⟨16687, 17199, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_188 :
    m9t08_05bb_odBoxOk 6
      ⟨17199, 17711, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_189 :
    m9t08_05bb_odBoxOk 6
      ⟨17711, 18223, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_190 :
    m9t08_05bb_odBoxOk 6
      ⟨18223, 18735, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_191 :
    m9t08_05bb_odBoxOk 6
      ⟨18735, 19247, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_192 :
    m9t08_05bb_odBoxOk 6
      ⟨19247, 19759, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_193 :
    m9t08_05bb_odBoxOk 6
      ⟨19759, 20271, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_194 :
    m9t08_05bb_odBoxOk 6
      ⟨20271, 20783, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_195 :
    m9t08_05bb_odBoxOk 6
      ⟨20783, 21295, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_196 :
    m9t08_05bb_odBoxOk 6
      ⟨21295, 21807, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_197 :
    m9t08_05bb_odBoxOk 6
      ⟨21807, 22831, 512, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_198 :
    m9t08_05bb_odBoxOk 6
      ⟨22831, 23855, 512, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_199 :
    m9t08_05bb_odBoxOk 6
      ⟨23855, 24879, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_200 :
    m9t08_05bb_odBoxOk 6
      ⟨24879, 25903, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_201 :
    m9t08_05bb_odBoxOk 6
      ⟨25903, 26927, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_202 :
    m9t08_05bb_odBoxOk 6
      ⟨26927, 27951, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_203 :
    m9t08_05bb_odBoxOk 6
      ⟨27951, 28975, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_204 :
    m9t08_05bb_odBoxOk 6
      ⟨57950, 59695, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_205 :
    m9t08_05bb_odBoxOk 6
      ⟨59695, 61440, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 6
      60 1
      4399 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 6
      60 1
      7 1 (m9t08_05bb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_59 <|
  hr
private theorem m9t08_05bb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 6
      60 1
      5855 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 6
      60 1
      4399 512 (m9t08_05bb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_119 <|
  hr
private theorem m9t08_05bb_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 6
      60 1
      13103 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 6
      60 1
      5855 512 (m9t08_05bb_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_179 <|
  hr
private theorem m9t08_05bb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 6
      60 1
      13103 512 m9t08_05bb_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od6_205 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_05bb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 6
      60 1
      7 1 m9t08_05bb_od6_boxes = true :=
  m9t08_05bb_od6_ok_s0 <|
  m9t08_05bb_od6_ok_s1 <|
  m9t08_05bb_od6_ok_s2 <|
  m9t08_05bb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
