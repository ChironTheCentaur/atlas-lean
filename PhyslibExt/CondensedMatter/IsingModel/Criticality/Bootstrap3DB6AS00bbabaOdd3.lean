/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabaCore

/-!
# Mixed Odd Chunk 3 for `[0.518312,0.5184]x[1.392,1.392125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6as_00bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00bbaba_od3_0 :
    b6as_00bbaba_odBoxOk 3
      ⟨256, 257, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_1 :
    b6as_00bbaba_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_2 :
    b6as_00bbaba_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_3 :
    b6as_00bbaba_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_4 :
    b6as_00bbaba_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_5 :
    b6as_00bbaba_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_6 :
    b6as_00bbaba_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_7 :
    b6as_00bbaba_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_8 :
    b6as_00bbaba_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_9 :
    b6as_00bbaba_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_10 :
    b6as_00bbaba_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_11 :
    b6as_00bbaba_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_12 :
    b6as_00bbaba_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_13 :
    b6as_00bbaba_odBoxOk 3
      ⟨281, 283, 64, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_14 :
    b6as_00bbaba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_15 :
    b6as_00bbaba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_16 :
    b6as_00bbaba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_17 :
    b6as_00bbaba_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_18 :
    b6as_00bbaba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_19 :
    b6as_00bbaba_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_20 :
    b6as_00bbaba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_21 :
    b6as_00bbaba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_22 :
    b6as_00bbaba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_23 :
    b6as_00bbaba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_24 :
    b6as_00bbaba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_25 :
    b6as_00bbaba_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_26 :
    b6as_00bbaba_odBoxOk 3
      ⟨583, 584, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_27 :
    b6as_00bbaba_odBoxOk 3
      ⟨584, 585, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_28 :
    b6as_00bbaba_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_29 :
    b6as_00bbaba_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_30 :
    b6as_00bbaba_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_31 :
    b6as_00bbaba_odBoxOk 3
      ⟨1173, 1174, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_32 :
    b6as_00bbaba_odBoxOk 3
      ⟨1174, 1175, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_33 :
    b6as_00bbaba_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_34 :
    b6as_00bbaba_odBoxOk 3
      ⟨1176, 1177, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_35 :
    b6as_00bbaba_odBoxOk 3
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_36 :
    b6as_00bbaba_odBoxOk 3
      ⟨1178, 1179, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_37 :
    b6as_00bbaba_odBoxOk 3
      ⟨2358, 2359, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_38 :
    b6as_00bbaba_odBoxOk 3
      ⟨2359, 2360, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_39 :
    b6as_00bbaba_odBoxOk 3
      ⟨2360, 2361, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_40 :
    b6as_00bbaba_odBoxOk 3
      ⟨2361, 2362, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_41 :
    b6as_00bbaba_odBoxOk 3
      ⟨2362, 2363, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_42 :
    b6as_00bbaba_odBoxOk 3
      ⟨2363, 2364, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_43 :
    b6as_00bbaba_odBoxOk 3
      ⟨4728, 4729, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_44 :
    b6as_00bbaba_odBoxOk 3
      ⟨4729, 4730, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_45 :
    b6as_00bbaba_odBoxOk 3
      ⟨4730, 4731, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_46 :
    b6as_00bbaba_odBoxOk 3
      ⟨4731, 4732, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_47 :
    b6as_00bbaba_odBoxOk 3
      ⟨4732, 4733, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_48 :
    b6as_00bbaba_odBoxOk 3
      ⟨4733, 4734, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_49 :
    b6as_00bbaba_odBoxOk 3
      ⟨4734, 4735, 1024, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_50 :
    b6as_00bbaba_odBoxOk 3
      ⟨4735, 4736, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_51 :
    b6as_00bbaba_odBoxOk 3
      ⟨4736, 4737, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_52 :
    b6as_00bbaba_odBoxOk 3
      ⟨4737, 4738, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_53 :
    b6as_00bbaba_odBoxOk 3
      ⟨4738, 4739, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_54 :
    b6as_00bbaba_odBoxOk 3
      ⟨4739, 4740, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_55 :
    b6as_00bbaba_odBoxOk 3
      ⟨4740, 4741, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_56 :
    b6as_00bbaba_odBoxOk 3
      ⟨4741, 4743, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_57 :
    b6as_00bbaba_odBoxOk 3
      ⟨4743, 4745, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_58 :
    b6as_00bbaba_odBoxOk 3
      ⟨4745, 4747, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_59 :
    b6as_00bbaba_odBoxOk 3
      ⟨4747, 4749, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_60 :
    b6as_00bbaba_odBoxOk 3
      ⟨4749, 4751, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_61 :
    b6as_00bbaba_odBoxOk 3
      ⟨4751, 4753, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_62 :
    b6as_00bbaba_odBoxOk 3
      ⟨4753, 4757, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_63 :
    b6as_00bbaba_odBoxOk 3
      ⟨4757, 4761, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_64 :
    b6as_00bbaba_odBoxOk 3
      ⟨4761, 4765, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_65 :
    b6as_00bbaba_odBoxOk 3
      ⟨4765, 4769, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_66 :
    b6as_00bbaba_odBoxOk 3
      ⟨4769, 4773, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_67 :
    b6as_00bbaba_odBoxOk 3
      ⟨4773, 4777, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_68 :
    b6as_00bbaba_odBoxOk 3
      ⟨4777, 4781, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_69 :
    b6as_00bbaba_odBoxOk 3
      ⟨4781, 4785, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_70 :
    b6as_00bbaba_odBoxOk 3
      ⟨4785, 4793, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_71 :
    b6as_00bbaba_odBoxOk 3
      ⟨4793, 4801, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_72 :
    b6as_00bbaba_odBoxOk 3
      ⟨4801, 4809, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_73 :
    b6as_00bbaba_odBoxOk 3
      ⟨4809, 4817, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_74 :
    b6as_00bbaba_odBoxOk 3
      ⟨4817, 4825, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_75 :
    b6as_00bbaba_odBoxOk 3
      ⟨4825, 4833, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_76 :
    b6as_00bbaba_odBoxOk 3
      ⟨4833, 4841, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_77 :
    b6as_00bbaba_odBoxOk 3
      ⟨4841, 4849, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_78 :
    b6as_00bbaba_odBoxOk 3
      ⟨4849, 4857, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_79 :
    b6as_00bbaba_odBoxOk 3
      ⟨4857, 4865, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_80 :
    b6as_00bbaba_odBoxOk 3
      ⟨4865, 4873, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_81 :
    b6as_00bbaba_odBoxOk 3
      ⟨4873, 4889, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_82 :
    b6as_00bbaba_odBoxOk 3
      ⟨4889, 4905, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_83 :
    b6as_00bbaba_odBoxOk 3
      ⟨4905, 4921, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_84 :
    b6as_00bbaba_odBoxOk 3
      ⟨4921, 4937, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_85 :
    b6as_00bbaba_odBoxOk 3
      ⟨4937, 4953, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_86 :
    b6as_00bbaba_odBoxOk 3
      ⟨4953, 4969, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_87 :
    b6as_00bbaba_odBoxOk 3
      ⟨4969, 4985, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_88 :
    b6as_00bbaba_odBoxOk 3
      ⟨4985, 5001, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_89 :
    b6as_00bbaba_odBoxOk 3
      ⟨5001, 5017, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_90 :
    b6as_00bbaba_odBoxOk 3
      ⟨5017, 5033, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_91 :
    b6as_00bbaba_odBoxOk 3
      ⟨5033, 5049, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_92 :
    b6as_00bbaba_odBoxOk 3
      ⟨5049, 5065, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_93 :
    b6as_00bbaba_odBoxOk 3
      ⟨5065, 5081, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_94 :
    b6as_00bbaba_odBoxOk 3
      ⟨5081, 5097, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_95 :
    b6as_00bbaba_odBoxOk 3
      ⟨5097, 5113, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_96 :
    b6as_00bbaba_odBoxOk 3
      ⟨5113, 5129, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_97 :
    b6as_00bbaba_odBoxOk 3
      ⟨5129, 5145, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_98 :
    b6as_00bbaba_odBoxOk 3
      ⟨5145, 5161, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_99 :
    b6as_00bbaba_odBoxOk 3
      ⟨5161, 5177, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_100 :
    b6as_00bbaba_odBoxOk 3
      ⟨5177, 5193, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_101 :
    b6as_00bbaba_odBoxOk 3
      ⟨5193, 5225, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_102 :
    b6as_00bbaba_odBoxOk 3
      ⟨5225, 5257, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_103 :
    b6as_00bbaba_odBoxOk 3
      ⟨5257, 5289, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_104 :
    b6as_00bbaba_odBoxOk 3
      ⟨5289, 5321, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_105 :
    b6as_00bbaba_odBoxOk 3
      ⟨5321, 5353, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_106 :
    b6as_00bbaba_odBoxOk 3
      ⟨5353, 5385, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_107 :
    b6as_00bbaba_odBoxOk 3
      ⟨5385, 5417, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_108 :
    b6as_00bbaba_odBoxOk 3
      ⟨5417, 5449, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_109 :
    b6as_00bbaba_odBoxOk 3
      ⟨5449, 5481, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_110 :
    b6as_00bbaba_odBoxOk 3
      ⟨5481, 5513, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_111 :
    b6as_00bbaba_odBoxOk 3
      ⟨5513, 5545, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_112 :
    b6as_00bbaba_odBoxOk 3
      ⟨5545, 5577, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_113 :
    b6as_00bbaba_odBoxOk 3
      ⟨5577, 5593, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_114 :
    b6as_00bbaba_odBoxOk 3
      ⟨5593, 5609, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_115 :
    b6as_00bbaba_odBoxOk 3
      ⟨5609, 5625, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_116 :
    b6as_00bbaba_odBoxOk 3
      ⟨5625, 5641, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_117 :
    b6as_00bbaba_odBoxOk 3
      ⟨5641, 5657, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_118 :
    b6as_00bbaba_odBoxOk 3
      ⟨5657, 5673, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_119 :
    b6as_00bbaba_odBoxOk 3
      ⟨5673, 5689, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_120 :
    b6as_00bbaba_odBoxOk 3
      ⟨5689, 5705, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_121 :
    b6as_00bbaba_odBoxOk 3
      ⟨5705, 5721, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_122 :
    b6as_00bbaba_odBoxOk 3
      ⟨5721, 5737, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_123 :
    b6as_00bbaba_odBoxOk 3
      ⟨5737, 5753, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_124 :
    b6as_00bbaba_odBoxOk 3
      ⟨5753, 5769, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_125 :
    b6as_00bbaba_odBoxOk 3
      ⟨5769, 5785, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_126 :
    b6as_00bbaba_odBoxOk 3
      ⟨5785, 5801, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_127 :
    b6as_00bbaba_odBoxOk 3
      ⟨5801, 5817, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_128 :
    b6as_00bbaba_odBoxOk 3
      ⟨5817, 5833, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_129 :
    b6as_00bbaba_odBoxOk 3
      ⟨5833, 5849, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_130 :
    b6as_00bbaba_odBoxOk 3
      ⟨5849, 5865, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_131 :
    b6as_00bbaba_odBoxOk 3
      ⟨5865, 5881, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_132 :
    b6as_00bbaba_odBoxOk 3
      ⟨5881, 5897, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_133 :
    b6as_00bbaba_odBoxOk 3
      ⟨5897, 5913, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_134 :
    b6as_00bbaba_odBoxOk 3
      ⟨5913, 5929, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_135 :
    b6as_00bbaba_odBoxOk 3
      ⟨5929, 5945, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_136 :
    b6as_00bbaba_odBoxOk 3
      ⟨5945, 5961, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_137 :
    b6as_00bbaba_odBoxOk 3
      ⟨5961, 5977, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_138 :
    b6as_00bbaba_odBoxOk 3
      ⟨5977, 5993, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_139 :
    b6as_00bbaba_odBoxOk 3
      ⟨5993, 6009, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_140 :
    b6as_00bbaba_odBoxOk 3
      ⟨6009, 6025, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_141 :
    b6as_00bbaba_odBoxOk 3
      ⟨6025, 6041, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_142 :
    b6as_00bbaba_odBoxOk 3
      ⟨6041, 6057, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_143 :
    b6as_00bbaba_odBoxOk 3
      ⟨6057, 6073, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_144 :
    b6as_00bbaba_odBoxOk 3
      ⟨6073, 6089, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_145 :
    b6as_00bbaba_odBoxOk 3
      ⟨6089, 6105, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_146 :
    b6as_00bbaba_odBoxOk 3
      ⟨6105, 6121, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_147 :
    b6as_00bbaba_odBoxOk 3
      ⟨6121, 6137, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_148 :
    b6as_00bbaba_odBoxOk 3
      ⟨6137, 6153, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_149 :
    b6as_00bbaba_odBoxOk 3
      ⟨6153, 6169, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_150 :
    b6as_00bbaba_odBoxOk 3
      ⟨6169, 6185, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_151 :
    b6as_00bbaba_odBoxOk 3
      ⟨6185, 6217, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_152 :
    b6as_00bbaba_odBoxOk 3
      ⟨6217, 6249, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_153 :
    b6as_00bbaba_odBoxOk 3
      ⟨6249, 6281, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_154 :
    b6as_00bbaba_odBoxOk 3
      ⟨6281, 6313, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_155 :
    b6as_00bbaba_odBoxOk 3
      ⟨6313, 6345, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_156 :
    b6as_00bbaba_odBoxOk 3
      ⟨6345, 6377, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_157 :
    b6as_00bbaba_odBoxOk 3
      ⟨6377, 6409, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_158 :
    b6as_00bbaba_odBoxOk 3
      ⟨6409, 6441, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_159 :
    b6as_00bbaba_odBoxOk 3
      ⟨6441, 6473, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_160 :
    b6as_00bbaba_odBoxOk 3
      ⟨6473, 6505, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_161 :
    b6as_00bbaba_odBoxOk 3
      ⟨6505, 6537, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_162 :
    b6as_00bbaba_odBoxOk 3
      ⟨6537, 6569, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_163 :
    b6as_00bbaba_odBoxOk 3
      ⟨6569, 6601, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_164 :
    b6as_00bbaba_odBoxOk 3
      ⟨6601, 6665, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_165 :
    b6as_00bbaba_odBoxOk 3
      ⟨6665, 6729, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_166 :
    b6as_00bbaba_odBoxOk 3
      ⟨6729, 6793, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_167 :
    b6as_00bbaba_odBoxOk 3
      ⟨6793, 6857, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_168 :
    b6as_00bbaba_odBoxOk 3
      ⟨6857, 6921, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_169 :
    b6as_00bbaba_odBoxOk 3
      ⟨6921, 6985, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_170 :
    b6as_00bbaba_odBoxOk 3
      ⟨6985, 7049, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_171 :
    b6as_00bbaba_odBoxOk 3
      ⟨7049, 7113, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_172 :
    b6as_00bbaba_odBoxOk 3
      ⟨7113, 7177, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_173 :
    b6as_00bbaba_odBoxOk 3
      ⟨7177, 7241, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_174 :
    b6as_00bbaba_odBoxOk 3
      ⟨7241, 7305, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_175 :
    b6as_00bbaba_odBoxOk 3
      ⟨7305, 7369, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_176 :
    b6as_00bbaba_odBoxOk 3
      ⟨7369, 7433, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_177 :
    b6as_00bbaba_odBoxOk 3
      ⟨7433, 7497, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_178 :
    b6as_00bbaba_odBoxOk 3
      ⟨7497, 7625, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_179 :
    b6as_00bbaba_odBoxOk 3
      ⟨7625, 7753, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_180 :
    b6as_00bbaba_odBoxOk 3
      ⟨7753, 7881, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_181 :
    b6as_00bbaba_odBoxOk 3
      ⟨7881, 8009, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_182 :
    b6as_00bbaba_odBoxOk 3
      ⟨8009, 8137, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_183 :
    b6as_00bbaba_odBoxOk 3
      ⟨8137, 8265, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_184 :
    b6as_00bbaba_odBoxOk 3
      ⟨8265, 8393, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_185 :
    b6as_00bbaba_odBoxOk 3
      ⟨8393, 8521, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_186 :
    b6as_00bbaba_odBoxOk 3
      ⟨8521, 8649, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_187 :
    b6as_00bbaba_odBoxOk 3
      ⟨8649, 8777, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_188 :
    b6as_00bbaba_odBoxOk 3
      ⟨8777, 8905, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_189 :
    b6as_00bbaba_odBoxOk 3
      ⟨8905, 9033, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_190 :
    b6as_00bbaba_odBoxOk 3
      ⟨9033, 9161, 1024, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_191 :
    b6as_00bbaba_odBoxOk 3
      ⟨9161, 9289, 1024, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_192 :
    b6as_00bbaba_odBoxOk 3
      ⟨9289, 9417, 1024, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_193 :
    b6as_00bbaba_odBoxOk 3
      ⟨9417, 9545, 1024, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_194 :
    b6as_00bbaba_odBoxOk 3
      ⟨9545, 9673, 1024, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_195 :
    b6as_00bbaba_odBoxOk 3
      ⟨9673, 9929, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_196 :
    b6as_00bbaba_odBoxOk 3
      ⟨9929, 10185, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_197 :
    b6as_00bbaba_odBoxOk 3
      ⟨10185, 10441, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_198 :
    b6as_00bbaba_odBoxOk 3
      ⟨10441, 10697, 1024, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_199 :
    b6as_00bbaba_odBoxOk 3
      ⟨10697, 10953, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_200 :
    b6as_00bbaba_odBoxOk 3
      ⟨10953, 11209, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_201 :
    b6as_00bbaba_odBoxOk 3
      ⟨11209, 11465, 1024, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_202 :
    b6as_00bbaba_odBoxOk 3
      ⟨11465, 11721, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_203 :
    b6as_00bbaba_odBoxOk 3
      ⟨11721, 11977, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_204 :
    b6as_00bbaba_odBoxOk 3
      ⟨11977, 12233, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_205 :
    b6as_00bbaba_odBoxOk 3
      ⟨12233, 12489, 1024, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_206 :
    b6as_00bbaba_odBoxOk 3
      ⟨12489, 12745, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_207 :
    b6as_00bbaba_odBoxOk 3
      ⟨12745, 13001, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_208 :
    b6as_00bbaba_odBoxOk 3
      ⟨13001, 13257, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_209 :
    b6as_00bbaba_odBoxOk 3
      ⟨13257, 13513, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_210 :
    b6as_00bbaba_odBoxOk 3
      ⟨13513, 13769, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_211 :
    b6as_00bbaba_odBoxOk 3
      ⟨13769, 14025, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_212 :
    b6as_00bbaba_odBoxOk 3
      ⟨14025, 14537, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_213 :
    b6as_00bbaba_odBoxOk 3
      ⟨14537, 15049, 1024, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_214 :
    b6as_00bbaba_odBoxOk 3
      ⟨15049, 15561, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_215 :
    b6as_00bbaba_odBoxOk 3
      ⟨15561, 16073, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_216 :
    b6as_00bbaba_odBoxOk 3
      ⟨16073, 16585, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_217 :
    b6as_00bbaba_odBoxOk 3
      ⟨16585, 17097, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_218 :
    b6as_00bbaba_odBoxOk 3
      ⟨17097, 17609, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_219 :
    b6as_00bbaba_odBoxOk 3
      ⟨17609, 18121, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_220 :
    b6as_00bbaba_odBoxOk 3
      ⟨18121, 18633, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_221 :
    b6as_00bbaba_odBoxOk 3
      ⟨18633, 19145, 1024, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_222 :
    b6as_00bbaba_odBoxOk 3
      ⟨19145, 19657, 1024, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_223 :
    b6as_00bbaba_odBoxOk 3
      ⟨19657, 20169, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_224 :
    b6as_00bbaba_odBoxOk 3
      ⟨20169, 20681, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_225 :
    b6as_00bbaba_odBoxOk 3
      ⟨20681, 21193, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_226 :
    b6as_00bbaba_odBoxOk 3
      ⟨21193, 21705, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_227 :
    b6as_00bbaba_odBoxOk 3
      ⟨21705, 22729, 1024, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_228 :
    b6as_00bbaba_odBoxOk 3
      ⟨22729, 23753, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_229 :
    b6as_00bbaba_odBoxOk 3
      ⟨23753, 24777, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_230 :
    b6as_00bbaba_odBoxOk 3
      ⟨24777, 25801, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_231 :
    b6as_00bbaba_odBoxOk 3
      ⟨25801, 26825, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_232 :
    b6as_00bbaba_odBoxOk 3
      ⟨26825, 27849, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_233 :
    b6as_00bbaba_odBoxOk 3
      ⟨27849, 28873, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_234 :
    b6as_00bbaba_odBoxOk 3
      ⟨28873, 29897, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_235 :
    b6as_00bbaba_odBoxOk 3
      ⟨29897, 30921, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_236 :
    b6as_00bbaba_odBoxOk 3
      ⟨30921, 31945, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_237 :
    b6as_00bbaba_odBoxOk 3
      ⟨31945, 32969, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_238 :
    b6as_00bbaba_odBoxOk 3
      ⟨32969, 33993, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_239 :
    b6as_00bbaba_odBoxOk 3
      ⟨33993, 35017, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_240 :
    b6as_00bbaba_odBoxOk 3
      ⟨35017, 36041, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_241 :
    b6as_00bbaba_odBoxOk 3
      ⟨36041, 38089, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_242 :
    b6as_00bbaba_odBoxOk 3
      ⟨38089, 40137, 1024, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_243 :
    b6as_00bbaba_odBoxOk 3
      ⟨40137, 42185, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_244 :
    b6as_00bbaba_odBoxOk 3
      ⟨42185, 44233, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_245 :
    b6as_00bbaba_odBoxOk 3
      ⟨44233, 46281, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_246 :
    b6as_00bbaba_odBoxOk 3
      ⟨46281, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 3
      48 1
      4749 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 3
      48 1
      4 1 (b6as_00bbaba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_59 <|
  hr
private theorem b6as_00bbaba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 3
      48 1
      5689 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 3
      48 1
      4749 1024 (b6as_00bbaba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_119 <|
  hr
private theorem b6as_00bbaba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 3
      48 1
      7753 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 3
      48 1
      5689 1024 (b6as_00bbaba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_179 <|
  hr
private theorem b6as_00bbaba_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 3
      48 1
      35017 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 3
      48 1
      7753 1024 (b6as_00bbaba_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_239 <|
  hr
private theorem b6as_00bbaba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 3
      48 1
      35017 1024 b6as_00bbaba_od3_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbaba_od3_246 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6as_00bbaba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbaba_pPos b6as_00bbaba_pNeg b6as_00bbaba_pPosCol b6as_00bbaba_pNegCol
      41465 41472 111360 111370 80000 3
      48 1
      4 1 b6as_00bbaba_od3_boxes = true :=
  b6as_00bbaba_od3_ok_s0 <|
  b6as_00bbaba_od3_ok_s1 <|
  b6as_00bbaba_od3_ok_s2 <|
  b6as_00bbaba_od3_ok_s3 <|
  b6as_00bbaba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
