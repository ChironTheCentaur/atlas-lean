/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02baCore

/-!
# Mixed Odd Chunk 3 for `[0.518225,0.5184]x[1.3975,1.39775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r2b_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_02ba_od3_0 :
    b6r2b_02ba_odBoxOk 3
      ⟨512, 513, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_1 :
    b6r2b_02ba_odBoxOk 3
      ⟨513, 515, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_2 :
    b6r2b_02ba_odBoxOk 3
      ⟨515, 519, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_3 :
    b6r2b_02ba_odBoxOk 3
      ⟨519, 523, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_4 :
    b6r2b_02ba_odBoxOk 3
      ⟨523, 527, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_5 :
    b6r2b_02ba_odBoxOk 3
      ⟨527, 531, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_6 :
    b6r2b_02ba_odBoxOk 3
      ⟨531, 535, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_7 :
    b6r2b_02ba_odBoxOk 3
      ⟨535, 539, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_8 :
    b6r2b_02ba_odBoxOk 3
      ⟨539, 543, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_9 :
    b6r2b_02ba_odBoxOk 3
      ⟨543, 547, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_10 :
    b6r2b_02ba_odBoxOk 3
      ⟨547, 551, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_11 :
    b6r2b_02ba_odBoxOk 3
      ⟨551, 555, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_12 :
    b6r2b_02ba_odBoxOk 3
      ⟨555, 559, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_13 :
    b6r2b_02ba_odBoxOk 3
      ⟨559, 561, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_14 :
    b6r2b_02ba_odBoxOk 3
      ⟨561, 563, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_15 :
    b6r2b_02ba_odBoxOk 3
      ⟨563, 565, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_16 :
    b6r2b_02ba_odBoxOk 3
      ⟨565, 567, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_17 :
    b6r2b_02ba_odBoxOk 3
      ⟨567, 569, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_18 :
    b6r2b_02ba_odBoxOk 3
      ⟨569, 571, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_19 :
    b6r2b_02ba_odBoxOk 3
      ⟨571, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_20 :
    b6r2b_02ba_odBoxOk 3
      ⟨573, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_21 :
    b6r2b_02ba_odBoxOk 3
      ⟨575, 577, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_22 :
    b6r2b_02ba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_23 :
    b6r2b_02ba_odBoxOk 3
      ⟨578, 579, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_24 :
    b6r2b_02ba_odBoxOk 3
      ⟨579, 580, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_25 :
    b6r2b_02ba_odBoxOk 3
      ⟨580, 581, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_26 :
    b6r2b_02ba_odBoxOk 3
      ⟨1162, 1163, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_27 :
    b6r2b_02ba_odBoxOk 3
      ⟨1163, 1164, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_28 :
    b6r2b_02ba_odBoxOk 3
      ⟨1164, 1165, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_29 :
    b6r2b_02ba_odBoxOk 3
      ⟨1165, 1166, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_30 :
    b6r2b_02ba_odBoxOk 3
      ⟨1166, 1167, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_31 :
    b6r2b_02ba_odBoxOk 3
      ⟨1167, 1168, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_32 :
    b6r2b_02ba_odBoxOk 3
      ⟨1168, 1169, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_33 :
    b6r2b_02ba_odBoxOk 3
      ⟨1169, 1170, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_34 :
    b6r2b_02ba_odBoxOk 3
      ⟨1170, 1171, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_35 :
    b6r2b_02ba_odBoxOk 3
      ⟨1171, 1172, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_36 :
    b6r2b_02ba_odBoxOk 3
      ⟨2344, 2345, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_37 :
    b6r2b_02ba_odBoxOk 3
      ⟨2345, 2346, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_38 :
    b6r2b_02ba_odBoxOk 3
      ⟨2346, 2347, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_39 :
    b6r2b_02ba_odBoxOk 3
      ⟨2347, 2348, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_40 :
    b6r2b_02ba_odBoxOk 3
      ⟨2348, 2349, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_41 :
    b6r2b_02ba_odBoxOk 3
      ⟨2349, 2350, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_42 :
    b6r2b_02ba_odBoxOk 3
      ⟨2350, 2351, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_43 :
    b6r2b_02ba_odBoxOk 3
      ⟨2351, 2352, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_44 :
    b6r2b_02ba_odBoxOk 3
      ⟨2352, 2353, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_45 :
    b6r2b_02ba_odBoxOk 3
      ⟨4706, 4707, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_46 :
    b6r2b_02ba_odBoxOk 3
      ⟨4707, 4708, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_47 :
    b6r2b_02ba_odBoxOk 3
      ⟨4708, 4709, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_48 :
    b6r2b_02ba_odBoxOk 3
      ⟨4709, 4710, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_49 :
    b6r2b_02ba_odBoxOk 3
      ⟨4710, 4711, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_50 :
    b6r2b_02ba_odBoxOk 3
      ⟨4711, 4712, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_51 :
    b6r2b_02ba_odBoxOk 3
      ⟨4712, 4713, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_52 :
    b6r2b_02ba_odBoxOk 3
      ⟨4713, 4714, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_53 :
    b6r2b_02ba_odBoxOk 3
      ⟨4714, 4715, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_54 :
    b6r2b_02ba_odBoxOk 3
      ⟨4715, 4716, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_55 :
    b6r2b_02ba_odBoxOk 3
      ⟨4716, 4717, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_56 :
    b6r2b_02ba_odBoxOk 3
      ⟨4717, 4719, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_57 :
    b6r2b_02ba_odBoxOk 3
      ⟨4719, 4721, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_58 :
    b6r2b_02ba_odBoxOk 3
      ⟨4721, 4723, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_59 :
    b6r2b_02ba_odBoxOk 3
      ⟨4723, 4725, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_60 :
    b6r2b_02ba_odBoxOk 3
      ⟨4725, 4727, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_61 :
    b6r2b_02ba_odBoxOk 3
      ⟨4727, 4729, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_62 :
    b6r2b_02ba_odBoxOk 3
      ⟨4729, 4731, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_63 :
    b6r2b_02ba_odBoxOk 3
      ⟨4731, 4733, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_64 :
    b6r2b_02ba_odBoxOk 3
      ⟨4733, 4737, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_65 :
    b6r2b_02ba_odBoxOk 3
      ⟨4737, 4741, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_66 :
    b6r2b_02ba_odBoxOk 3
      ⟨4741, 4745, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_67 :
    b6r2b_02ba_odBoxOk 3
      ⟨4745, 4749, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_68 :
    b6r2b_02ba_odBoxOk 3
      ⟨4749, 4753, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_69 :
    b6r2b_02ba_odBoxOk 3
      ⟨4753, 4757, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_70 :
    b6r2b_02ba_odBoxOk 3
      ⟨4757, 4761, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_71 :
    b6r2b_02ba_odBoxOk 3
      ⟨4761, 4765, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_72 :
    b6r2b_02ba_odBoxOk 3
      ⟨4765, 4769, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_73 :
    b6r2b_02ba_odBoxOk 3
      ⟨4769, 4777, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_74 :
    b6r2b_02ba_odBoxOk 3
      ⟨4777, 4785, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_75 :
    b6r2b_02ba_odBoxOk 3
      ⟨4785, 4793, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_76 :
    b6r2b_02ba_odBoxOk 3
      ⟨4793, 4801, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_77 :
    b6r2b_02ba_odBoxOk 3
      ⟨4801, 4809, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_78 :
    b6r2b_02ba_odBoxOk 3
      ⟨4809, 4817, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_79 :
    b6r2b_02ba_odBoxOk 3
      ⟨4817, 4825, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_80 :
    b6r2b_02ba_odBoxOk 3
      ⟨4825, 4833, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_81 :
    b6r2b_02ba_odBoxOk 3
      ⟨4833, 4841, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_82 :
    b6r2b_02ba_odBoxOk 3
      ⟨4841, 4849, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_83 :
    b6r2b_02ba_odBoxOk 3
      ⟨4849, 4857, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_84 :
    b6r2b_02ba_odBoxOk 3
      ⟨4857, 4865, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_85 :
    b6r2b_02ba_odBoxOk 3
      ⟨4865, 4873, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_86 :
    b6r2b_02ba_odBoxOk 3
      ⟨4873, 4881, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_87 :
    b6r2b_02ba_odBoxOk 3
      ⟨4881, 4897, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_88 :
    b6r2b_02ba_odBoxOk 3
      ⟨4897, 4913, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_89 :
    b6r2b_02ba_odBoxOk 3
      ⟨4913, 4929, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_90 :
    b6r2b_02ba_odBoxOk 3
      ⟨4929, 4945, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_91 :
    b6r2b_02ba_odBoxOk 3
      ⟨4945, 4961, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_92 :
    b6r2b_02ba_odBoxOk 3
      ⟨4961, 4977, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_93 :
    b6r2b_02ba_odBoxOk 3
      ⟨4977, 4993, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_94 :
    b6r2b_02ba_odBoxOk 3
      ⟨4993, 5009, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_95 :
    b6r2b_02ba_odBoxOk 3
      ⟨5009, 5025, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_96 :
    b6r2b_02ba_odBoxOk 3
      ⟨5025, 5041, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_97 :
    b6r2b_02ba_odBoxOk 3
      ⟨5041, 5057, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_98 :
    b6r2b_02ba_odBoxOk 3
      ⟨5057, 5073, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_99 :
    b6r2b_02ba_odBoxOk 3
      ⟨5073, 5089, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_100 :
    b6r2b_02ba_odBoxOk 3
      ⟨5089, 5105, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_101 :
    b6r2b_02ba_odBoxOk 3
      ⟨5105, 5121, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_102 :
    b6r2b_02ba_odBoxOk 3
      ⟨5121, 5137, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_103 :
    b6r2b_02ba_odBoxOk 3
      ⟨5137, 5153, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_104 :
    b6r2b_02ba_odBoxOk 3
      ⟨5153, 5169, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_105 :
    b6r2b_02ba_odBoxOk 3
      ⟨5169, 5185, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_106 :
    b6r2b_02ba_odBoxOk 3
      ⟨5185, 5201, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_107 :
    b6r2b_02ba_odBoxOk 3
      ⟨5201, 5217, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_108 :
    b6r2b_02ba_odBoxOk 3
      ⟨5217, 5233, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_109 :
    b6r2b_02ba_odBoxOk 3
      ⟨5233, 5249, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_110 :
    b6r2b_02ba_odBoxOk 3
      ⟨5249, 5265, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_111 :
    b6r2b_02ba_odBoxOk 3
      ⟨5265, 5281, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_112 :
    b6r2b_02ba_odBoxOk 3
      ⟨5281, 5297, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_113 :
    b6r2b_02ba_odBoxOk 3
      ⟨5297, 5313, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_114 :
    b6r2b_02ba_odBoxOk 3
      ⟨5313, 5329, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_115 :
    b6r2b_02ba_odBoxOk 3
      ⟨5329, 5345, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_116 :
    b6r2b_02ba_odBoxOk 3
      ⟨5345, 5361, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_117 :
    b6r2b_02ba_odBoxOk 3
      ⟨5361, 5377, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_118 :
    b6r2b_02ba_odBoxOk 3
      ⟨5377, 5393, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_119 :
    b6r2b_02ba_odBoxOk 3
      ⟨5393, 5409, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_120 :
    b6r2b_02ba_odBoxOk 3
      ⟨5409, 5425, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_121 :
    b6r2b_02ba_odBoxOk 3
      ⟨5425, 5441, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_122 :
    b6r2b_02ba_odBoxOk 3
      ⟨5441, 5457, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_123 :
    b6r2b_02ba_odBoxOk 3
      ⟨5457, 5473, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_124 :
    b6r2b_02ba_odBoxOk 3
      ⟨5473, 5489, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_125 :
    b6r2b_02ba_odBoxOk 3
      ⟨5489, 5505, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_126 :
    b6r2b_02ba_odBoxOk 3
      ⟨5505, 5521, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_127 :
    b6r2b_02ba_odBoxOk 3
      ⟨5521, 5537, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_128 :
    b6r2b_02ba_odBoxOk 3
      ⟨5537, 5553, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_129 :
    b6r2b_02ba_odBoxOk 3
      ⟨5553, 5569, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_130 :
    b6r2b_02ba_odBoxOk 3
      ⟨5569, 5585, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_131 :
    b6r2b_02ba_odBoxOk 3
      ⟨5585, 5617, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_132 :
    b6r2b_02ba_odBoxOk 3
      ⟨5617, 5649, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_133 :
    b6r2b_02ba_odBoxOk 3
      ⟨5649, 5681, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_134 :
    b6r2b_02ba_odBoxOk 3
      ⟨5681, 5713, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_135 :
    b6r2b_02ba_odBoxOk 3
      ⟨5713, 5745, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_136 :
    b6r2b_02ba_odBoxOk 3
      ⟨5745, 5777, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_137 :
    b6r2b_02ba_odBoxOk 3
      ⟨5777, 5809, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_138 :
    b6r2b_02ba_odBoxOk 3
      ⟨5809, 5841, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_139 :
    b6r2b_02ba_odBoxOk 3
      ⟨5841, 5873, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_140 :
    b6r2b_02ba_odBoxOk 3
      ⟨5873, 5905, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_141 :
    b6r2b_02ba_odBoxOk 3
      ⟨5905, 5937, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_142 :
    b6r2b_02ba_odBoxOk 3
      ⟨5937, 5969, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_143 :
    b6r2b_02ba_odBoxOk 3
      ⟨5969, 6001, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_144 :
    b6r2b_02ba_odBoxOk 3
      ⟨6001, 6033, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_145 :
    b6r2b_02ba_odBoxOk 3
      ⟨6033, 6097, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_146 :
    b6r2b_02ba_odBoxOk 3
      ⟨6097, 6161, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_147 :
    b6r2b_02ba_odBoxOk 3
      ⟨6161, 6225, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_148 :
    b6r2b_02ba_odBoxOk 3
      ⟨6225, 6289, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_149 :
    b6r2b_02ba_odBoxOk 3
      ⟨6289, 6353, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_150 :
    b6r2b_02ba_odBoxOk 3
      ⟨6353, 6417, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_151 :
    b6r2b_02ba_odBoxOk 3
      ⟨6417, 6481, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_152 :
    b6r2b_02ba_odBoxOk 3
      ⟨6481, 6545, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_153 :
    b6r2b_02ba_odBoxOk 3
      ⟨6545, 6609, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_154 :
    b6r2b_02ba_odBoxOk 3
      ⟨6609, 6673, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_155 :
    b6r2b_02ba_odBoxOk 3
      ⟨6673, 6737, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_156 :
    b6r2b_02ba_odBoxOk 3
      ⟨6737, 6801, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_157 :
    b6r2b_02ba_odBoxOk 3
      ⟨6801, 6929, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_158 :
    b6r2b_02ba_odBoxOk 3
      ⟨6929, 7057, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_159 :
    b6r2b_02ba_odBoxOk 3
      ⟨7057, 7185, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_160 :
    b6r2b_02ba_odBoxOk 3
      ⟨7185, 7313, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_161 :
    b6r2b_02ba_odBoxOk 3
      ⟨7313, 7441, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_162 :
    b6r2b_02ba_odBoxOk 3
      ⟨7441, 7569, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_163 :
    b6r2b_02ba_odBoxOk 3
      ⟨7569, 7697, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_164 :
    b6r2b_02ba_odBoxOk 3
      ⟨7697, 7825, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_165 :
    b6r2b_02ba_odBoxOk 3
      ⟨7825, 7953, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_166 :
    b6r2b_02ba_odBoxOk 3
      ⟨7953, 8081, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_167 :
    b6r2b_02ba_odBoxOk 3
      ⟨8081, 8209, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_168 :
    b6r2b_02ba_odBoxOk 3
      ⟨8209, 8337, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_169 :
    b6r2b_02ba_odBoxOk 3
      ⟨8337, 8465, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_170 :
    b6r2b_02ba_odBoxOk 3
      ⟨8465, 8593, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_171 :
    b6r2b_02ba_odBoxOk 3
      ⟨8593, 8721, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_172 :
    b6r2b_02ba_odBoxOk 3
      ⟨8721, 8849, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_173 :
    b6r2b_02ba_odBoxOk 3
      ⟨8849, 9105, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_174 :
    b6r2b_02ba_odBoxOk 3
      ⟨9105, 9361, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_175 :
    b6r2b_02ba_odBoxOk 3
      ⟨9361, 9617, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_176 :
    b6r2b_02ba_odBoxOk 3
      ⟨9617, 9873, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_177 :
    b6r2b_02ba_odBoxOk 3
      ⟨9873, 10129, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_178 :
    b6r2b_02ba_odBoxOk 3
      ⟨10129, 10385, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_179 :
    b6r2b_02ba_odBoxOk 3
      ⟨10385, 10641, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_180 :
    b6r2b_02ba_odBoxOk 3
      ⟨10641, 10897, 1024, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_181 :
    b6r2b_02ba_odBoxOk 3
      ⟨10897, 11153, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_182 :
    b6r2b_02ba_odBoxOk 3
      ⟨11153, 11409, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_183 :
    b6r2b_02ba_odBoxOk 3
      ⟨11409, 11665, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_184 :
    b6r2b_02ba_odBoxOk 3
      ⟨11665, 11921, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_185 :
    b6r2b_02ba_odBoxOk 3
      ⟨11921, 12177, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_186 :
    b6r2b_02ba_odBoxOk 3
      ⟨12177, 12433, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_187 :
    b6r2b_02ba_odBoxOk 3
      ⟨12433, 12689, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_188 :
    b6r2b_02ba_odBoxOk 3
      ⟨12689, 12945, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_189 :
    b6r2b_02ba_odBoxOk 3
      ⟨12945, 13201, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_190 :
    b6r2b_02ba_odBoxOk 3
      ⟨13201, 13457, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_191 :
    b6r2b_02ba_odBoxOk 3
      ⟨13457, 13713, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_192 :
    b6r2b_02ba_odBoxOk 3
      ⟨13713, 13969, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_193 :
    b6r2b_02ba_odBoxOk 3
      ⟨13969, 14225, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_194 :
    b6r2b_02ba_odBoxOk 3
      ⟨14225, 14481, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_195 :
    b6r2b_02ba_odBoxOk 3
      ⟨14481, 14993, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_196 :
    b6r2b_02ba_odBoxOk 3
      ⟨14993, 15505, 1024, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_197 :
    b6r2b_02ba_odBoxOk 3
      ⟨15505, 16017, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_198 :
    b6r2b_02ba_odBoxOk 3
      ⟨16017, 16529, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_199 :
    b6r2b_02ba_odBoxOk 3
      ⟨16529, 17041, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_200 :
    b6r2b_02ba_odBoxOk 3
      ⟨17041, 17553, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_201 :
    b6r2b_02ba_odBoxOk 3
      ⟨17553, 18065, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_202 :
    b6r2b_02ba_odBoxOk 3
      ⟨18065, 18577, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_203 :
    b6r2b_02ba_odBoxOk 3
      ⟨18577, 19089, 1024, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_204 :
    b6r2b_02ba_odBoxOk 3
      ⟨19089, 19601, 1024, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_205 :
    b6r2b_02ba_odBoxOk 3
      ⟨19601, 20113, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_206 :
    b6r2b_02ba_odBoxOk 3
      ⟨20113, 20625, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_207 :
    b6r2b_02ba_odBoxOk 3
      ⟨20625, 21137, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_208 :
    b6r2b_02ba_odBoxOk 3
      ⟨21137, 22161, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_209 :
    b6r2b_02ba_odBoxOk 3
      ⟨22161, 23185, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_210 :
    b6r2b_02ba_odBoxOk 3
      ⟨23185, 24209, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_211 :
    b6r2b_02ba_odBoxOk 3
      ⟨24209, 25233, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_212 :
    b6r2b_02ba_odBoxOk 3
      ⟨25233, 26257, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_213 :
    b6r2b_02ba_odBoxOk 3
      ⟨26257, 27281, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_214 :
    b6r2b_02ba_odBoxOk 3
      ⟨27281, 28305, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_215 :
    b6r2b_02ba_odBoxOk 3
      ⟨28305, 29329, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_216 :
    b6r2b_02ba_odBoxOk 3
      ⟨29329, 30353, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_217 :
    b6r2b_02ba_odBoxOk 3
      ⟨30353, 31377, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_218 :
    b6r2b_02ba_odBoxOk 3
      ⟨31377, 32401, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_219 :
    b6r2b_02ba_odBoxOk 3
      ⟨32401, 34449, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_220 :
    b6r2b_02ba_odBoxOk 3
      ⟨34449, 36497, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_221 :
    b6r2b_02ba_odBoxOk 3
      ⟨36497, 38545, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_222 :
    b6r2b_02ba_odBoxOk 3
      ⟨38545, 40593, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_223 :
    b6r2b_02ba_odBoxOk 3
      ⟨40593, 42641, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_224 :
    b6r2b_02ba_odBoxOk 3
      ⟨42641, 44689, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_225 :
    b6r2b_02ba_odBoxOk 3
      ⟨44689, 46737, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_226 :
    b6r2b_02ba_odBoxOk 3
      ⟨46737, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 3
      48 1
      4725 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 3
      48 1
      4 1 (b6r2b_02ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_59 <|
  hr
private theorem b6r2b_02ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 3
      48 1
      5409 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 3
      48 1
      4725 1024 (b6r2b_02ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_119 <|
  hr
private theorem b6r2b_02ba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 3
      48 1
      10641 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 3
      48 1
      5409 1024 (b6r2b_02ba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_179 <|
  hr
private theorem b6r2b_02ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 3
      48 1
      10641 1024 b6r2b_02ba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od3_226 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_02ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 3
      48 1
      4 1 b6r2b_02ba_od3_boxes = true :=
  b6r2b_02ba_od3_ok_s0 <|
  b6r2b_02ba_od3_ok_s1 <|
  b6r2b_02ba_od3_ok_s2 <|
  b6r2b_02ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
