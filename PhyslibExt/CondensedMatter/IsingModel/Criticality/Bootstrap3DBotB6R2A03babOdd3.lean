/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03babCore

/-!
# Mixed Odd Chunk 3 for `[0.517613,0.5177]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r2a_03bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_03bab_od3_0 :
    b6r2a_03bab_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_1 :
    b6r2a_03bab_odBoxOk 3
      ⟨257, 259, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_2 :
    b6r2a_03bab_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_3 :
    b6r2a_03bab_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_4 :
    b6r2a_03bab_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_5 :
    b6r2a_03bab_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_6 :
    b6r2a_03bab_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_7 :
    b6r2a_03bab_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_8 :
    b6r2a_03bab_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_9 :
    b6r2a_03bab_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_10 :
    b6r2a_03bab_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_11 :
    b6r2a_03bab_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_12 :
    b6r2a_03bab_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_13 :
    b6r2a_03bab_odBoxOk 3
      ⟨281, 283, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_14 :
    b6r2a_03bab_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_15 :
    b6r2a_03bab_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_16 :
    b6r2a_03bab_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_17 :
    b6r2a_03bab_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_18 :
    b6r2a_03bab_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_19 :
    b6r2a_03bab_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_20 :
    b6r2a_03bab_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_21 :
    b6r2a_03bab_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_22 :
    b6r2a_03bab_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_23 :
    b6r2a_03bab_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_24 :
    b6r2a_03bab_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_25 :
    b6r2a_03bab_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_26 :
    b6r2a_03bab_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_27 :
    b6r2a_03bab_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_28 :
    b6r2a_03bab_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_29 :
    b6r2a_03bab_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_30 :
    b6r2a_03bab_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_31 :
    b6r2a_03bab_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_32 :
    b6r2a_03bab_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_33 :
    b6r2a_03bab_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_34 :
    b6r2a_03bab_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_35 :
    b6r2a_03bab_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_36 :
    b6r2a_03bab_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_37 :
    b6r2a_03bab_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_38 :
    b6r2a_03bab_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_39 :
    b6r2a_03bab_odBoxOk 3
      ⟨1183, 1184, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_40 :
    b6r2a_03bab_odBoxOk 3
      ⟨2368, 2369, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_41 :
    b6r2a_03bab_odBoxOk 3
      ⟨2369, 2370, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_42 :
    b6r2a_03bab_odBoxOk 3
      ⟨2370, 2371, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_43 :
    b6r2a_03bab_odBoxOk 3
      ⟨2371, 2372, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_44 :
    b6r2a_03bab_odBoxOk 3
      ⟨2372, 2373, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_45 :
    b6r2a_03bab_odBoxOk 3
      ⟨2373, 2374, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_46 :
    b6r2a_03bab_odBoxOk 3
      ⟨2374, 2375, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_47 :
    b6r2a_03bab_odBoxOk 3
      ⟨2375, 2376, 512, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_48 :
    b6r2a_03bab_odBoxOk 3
      ⟨4752, 4753, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_49 :
    b6r2a_03bab_odBoxOk 3
      ⟨4753, 4754, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_50 :
    b6r2a_03bab_odBoxOk 3
      ⟨4754, 4755, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_51 :
    b6r2a_03bab_odBoxOk 3
      ⟨4755, 4756, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_52 :
    b6r2a_03bab_odBoxOk 3
      ⟨4756, 4757, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_53 :
    b6r2a_03bab_odBoxOk 3
      ⟨4757, 4758, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_54 :
    b6r2a_03bab_odBoxOk 3
      ⟨4758, 4759, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_55 :
    b6r2a_03bab_odBoxOk 3
      ⟨4759, 4760, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_56 :
    b6r2a_03bab_odBoxOk 3
      ⟨4760, 4761, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_57 :
    b6r2a_03bab_odBoxOk 3
      ⟨4761, 4763, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_58 :
    b6r2a_03bab_odBoxOk 3
      ⟨4763, 4765, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_59 :
    b6r2a_03bab_odBoxOk 3
      ⟨4765, 4767, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_60 :
    b6r2a_03bab_odBoxOk 3
      ⟨4767, 4769, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_61 :
    b6r2a_03bab_odBoxOk 3
      ⟨4769, 4771, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_62 :
    b6r2a_03bab_odBoxOk 3
      ⟨4771, 4773, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_63 :
    b6r2a_03bab_odBoxOk 3
      ⟨4773, 4775, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_64 :
    b6r2a_03bab_odBoxOk 3
      ⟨4775, 4779, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_65 :
    b6r2a_03bab_odBoxOk 3
      ⟨4779, 4783, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_66 :
    b6r2a_03bab_odBoxOk 3
      ⟨4783, 4787, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_67 :
    b6r2a_03bab_odBoxOk 3
      ⟨4787, 4791, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_68 :
    b6r2a_03bab_odBoxOk 3
      ⟨4791, 4795, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_69 :
    b6r2a_03bab_odBoxOk 3
      ⟨4795, 4799, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_70 :
    b6r2a_03bab_odBoxOk 3
      ⟨4799, 4803, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_71 :
    b6r2a_03bab_odBoxOk 3
      ⟨4803, 4807, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_72 :
    b6r2a_03bab_odBoxOk 3
      ⟨4807, 4815, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_73 :
    b6r2a_03bab_odBoxOk 3
      ⟨4815, 4823, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_74 :
    b6r2a_03bab_odBoxOk 3
      ⟨4823, 4831, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_75 :
    b6r2a_03bab_odBoxOk 3
      ⟨4831, 4839, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_76 :
    b6r2a_03bab_odBoxOk 3
      ⟨4839, 4847, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_77 :
    b6r2a_03bab_odBoxOk 3
      ⟨4847, 4855, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_78 :
    b6r2a_03bab_odBoxOk 3
      ⟨4855, 4863, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_79 :
    b6r2a_03bab_odBoxOk 3
      ⟨4863, 4871, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_80 :
    b6r2a_03bab_odBoxOk 3
      ⟨4871, 4879, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_81 :
    b6r2a_03bab_odBoxOk 3
      ⟨4879, 4887, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_82 :
    b6r2a_03bab_odBoxOk 3
      ⟨4887, 4903, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_83 :
    b6r2a_03bab_odBoxOk 3
      ⟨4903, 4919, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_84 :
    b6r2a_03bab_odBoxOk 3
      ⟨4919, 4935, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_85 :
    b6r2a_03bab_odBoxOk 3
      ⟨4935, 4951, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_86 :
    b6r2a_03bab_odBoxOk 3
      ⟨4951, 4967, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_87 :
    b6r2a_03bab_odBoxOk 3
      ⟨4967, 4983, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_88 :
    b6r2a_03bab_odBoxOk 3
      ⟨4983, 4999, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_89 :
    b6r2a_03bab_odBoxOk 3
      ⟨4999, 5015, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_90 :
    b6r2a_03bab_odBoxOk 3
      ⟨5015, 5031, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_91 :
    b6r2a_03bab_odBoxOk 3
      ⟨5031, 5047, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_92 :
    b6r2a_03bab_odBoxOk 3
      ⟨5047, 5063, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_93 :
    b6r2a_03bab_odBoxOk 3
      ⟨5063, 5079, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_94 :
    b6r2a_03bab_odBoxOk 3
      ⟨5079, 5095, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_95 :
    b6r2a_03bab_odBoxOk 3
      ⟨5095, 5111, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_96 :
    b6r2a_03bab_odBoxOk 3
      ⟨5111, 5143, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_97 :
    b6r2a_03bab_odBoxOk 3
      ⟨5143, 5175, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_98 :
    b6r2a_03bab_odBoxOk 3
      ⟨5175, 5207, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_99 :
    b6r2a_03bab_odBoxOk 3
      ⟨5207, 5239, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_100 :
    b6r2a_03bab_odBoxOk 3
      ⟨5239, 5271, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_101 :
    b6r2a_03bab_odBoxOk 3
      ⟨5271, 5303, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_102 :
    b6r2a_03bab_odBoxOk 3
      ⟨5303, 5335, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_103 :
    b6r2a_03bab_odBoxOk 3
      ⟨5335, 5367, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_104 :
    b6r2a_03bab_odBoxOk 3
      ⟨5367, 5399, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_105 :
    b6r2a_03bab_odBoxOk 3
      ⟨5399, 5431, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_106 :
    b6r2a_03bab_odBoxOk 3
      ⟨5431, 5463, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_107 :
    b6r2a_03bab_odBoxOk 3
      ⟨5463, 5495, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_108 :
    b6r2a_03bab_odBoxOk 3
      ⟨5495, 5527, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_109 :
    b6r2a_03bab_odBoxOk 3
      ⟨5527, 5559, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_110 :
    b6r2a_03bab_odBoxOk 3
      ⟨5559, 5591, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_111 :
    b6r2a_03bab_odBoxOk 3
      ⟨5591, 5623, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_112 :
    b6r2a_03bab_odBoxOk 3
      ⟨5623, 5655, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_113 :
    b6r2a_03bab_odBoxOk 3
      ⟨5655, 5687, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_114 :
    b6r2a_03bab_odBoxOk 3
      ⟨5687, 5719, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_115 :
    b6r2a_03bab_odBoxOk 3
      ⟨5719, 5751, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_116 :
    b6r2a_03bab_odBoxOk 3
      ⟨5751, 5783, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_117 :
    b6r2a_03bab_odBoxOk 3
      ⟨5783, 5815, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_118 :
    b6r2a_03bab_odBoxOk 3
      ⟨5815, 5847, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_119 :
    b6r2a_03bab_odBoxOk 3
      ⟨5847, 5879, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_120 :
    b6r2a_03bab_odBoxOk 3
      ⟨5879, 5911, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_121 :
    b6r2a_03bab_odBoxOk 3
      ⟨5911, 5943, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_122 :
    b6r2a_03bab_odBoxOk 3
      ⟨5943, 5975, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_123 :
    b6r2a_03bab_odBoxOk 3
      ⟨5975, 6007, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_124 :
    b6r2a_03bab_odBoxOk 3
      ⟨6007, 6039, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_125 :
    b6r2a_03bab_odBoxOk 3
      ⟨6039, 6071, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_126 :
    b6r2a_03bab_odBoxOk 3
      ⟨6071, 6103, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_127 :
    b6r2a_03bab_odBoxOk 3
      ⟨6103, 6135, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_128 :
    b6r2a_03bab_odBoxOk 3
      ⟨6135, 6167, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_129 :
    b6r2a_03bab_odBoxOk 3
      ⟨6167, 6199, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_130 :
    b6r2a_03bab_odBoxOk 3
      ⟨6199, 6231, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_131 :
    b6r2a_03bab_odBoxOk 3
      ⟨6231, 6263, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_132 :
    b6r2a_03bab_odBoxOk 3
      ⟨6263, 6295, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_133 :
    b6r2a_03bab_odBoxOk 3
      ⟨6295, 6327, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_134 :
    b6r2a_03bab_odBoxOk 3
      ⟨6327, 6359, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_135 :
    b6r2a_03bab_odBoxOk 3
      ⟨6359, 6391, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_136 :
    b6r2a_03bab_odBoxOk 3
      ⟨6391, 6423, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_137 :
    b6r2a_03bab_odBoxOk 3
      ⟨6423, 6455, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_138 :
    b6r2a_03bab_odBoxOk 3
      ⟨6455, 6487, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_139 :
    b6r2a_03bab_odBoxOk 3
      ⟨6487, 6519, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_140 :
    b6r2a_03bab_odBoxOk 3
      ⟨6519, 6551, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_141 :
    b6r2a_03bab_odBoxOk 3
      ⟨6551, 6583, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_142 :
    b6r2a_03bab_odBoxOk 3
      ⟨6583, 6615, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_143 :
    b6r2a_03bab_odBoxOk 3
      ⟨6615, 6647, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_144 :
    b6r2a_03bab_odBoxOk 3
      ⟨6647, 6679, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_145 :
    b6r2a_03bab_odBoxOk 3
      ⟨6679, 6711, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_146 :
    b6r2a_03bab_odBoxOk 3
      ⟨6711, 6743, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_147 :
    b6r2a_03bab_odBoxOk 3
      ⟨6743, 6775, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_148 :
    b6r2a_03bab_odBoxOk 3
      ⟨6775, 6807, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_149 :
    b6r2a_03bab_odBoxOk 3
      ⟨6807, 6839, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_150 :
    b6r2a_03bab_odBoxOk 3
      ⟨6839, 6871, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_151 :
    b6r2a_03bab_odBoxOk 3
      ⟨6871, 6903, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_152 :
    b6r2a_03bab_odBoxOk 3
      ⟨6903, 6935, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_153 :
    b6r2a_03bab_odBoxOk 3
      ⟨6935, 6967, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_154 :
    b6r2a_03bab_odBoxOk 3
      ⟨6967, 6999, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_155 :
    b6r2a_03bab_odBoxOk 3
      ⟨6999, 7031, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_156 :
    b6r2a_03bab_odBoxOk 3
      ⟨7031, 7063, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_157 :
    b6r2a_03bab_odBoxOk 3
      ⟨7063, 7095, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_158 :
    b6r2a_03bab_odBoxOk 3
      ⟨7095, 7127, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_159 :
    b6r2a_03bab_odBoxOk 3
      ⟨7127, 7159, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_160 :
    b6r2a_03bab_odBoxOk 3
      ⟨7159, 7191, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_161 :
    b6r2a_03bab_odBoxOk 3
      ⟨7191, 7223, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_162 :
    b6r2a_03bab_odBoxOk 3
      ⟨7223, 7255, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_163 :
    b6r2a_03bab_odBoxOk 3
      ⟨7255, 7287, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_164 :
    b6r2a_03bab_odBoxOk 3
      ⟨7287, 7319, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_165 :
    b6r2a_03bab_odBoxOk 3
      ⟨7319, 7351, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_166 :
    b6r2a_03bab_odBoxOk 3
      ⟨7351, 7383, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_167 :
    b6r2a_03bab_odBoxOk 3
      ⟨7383, 7415, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_168 :
    b6r2a_03bab_odBoxOk 3
      ⟨7415, 7447, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_169 :
    b6r2a_03bab_odBoxOk 3
      ⟨7447, 7479, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_170 :
    b6r2a_03bab_odBoxOk 3
      ⟨7479, 7511, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_171 :
    b6r2a_03bab_odBoxOk 3
      ⟨7511, 7543, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_172 :
    b6r2a_03bab_odBoxOk 3
      ⟨7543, 7575, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_173 :
    b6r2a_03bab_odBoxOk 3
      ⟨7575, 7607, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_174 :
    b6r2a_03bab_odBoxOk 3
      ⟨7607, 7639, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_175 :
    b6r2a_03bab_odBoxOk 3
      ⟨7639, 7671, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_176 :
    b6r2a_03bab_odBoxOk 3
      ⟨7671, 7703, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_177 :
    b6r2a_03bab_odBoxOk 3
      ⟨7703, 7735, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_178 :
    b6r2a_03bab_odBoxOk 3
      ⟨7735, 7767, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_179 :
    b6r2a_03bab_odBoxOk 3
      ⟨7767, 7799, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_180 :
    b6r2a_03bab_odBoxOk 3
      ⟨7799, 7831, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_181 :
    b6r2a_03bab_odBoxOk 3
      ⟨7831, 7863, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_182 :
    b6r2a_03bab_odBoxOk 3
      ⟨7863, 7895, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_183 :
    b6r2a_03bab_odBoxOk 3
      ⟨7895, 7927, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_184 :
    b6r2a_03bab_odBoxOk 3
      ⟨7927, 7959, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_185 :
    b6r2a_03bab_odBoxOk 3
      ⟨7959, 7991, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_186 :
    b6r2a_03bab_odBoxOk 3
      ⟨7991, 8007, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_187 :
    b6r2a_03bab_odBoxOk 3
      ⟨8007, 8023, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_188 :
    b6r2a_03bab_odBoxOk 3
      ⟨8023, 8039, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_189 :
    b6r2a_03bab_odBoxOk 3
      ⟨8039, 8055, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_190 :
    b6r2a_03bab_odBoxOk 3
      ⟨8055, 8071, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_191 :
    b6r2a_03bab_odBoxOk 3
      ⟨8071, 8087, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_192 :
    b6r2a_03bab_odBoxOk 3
      ⟨8087, 8103, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_193 :
    b6r2a_03bab_odBoxOk 3
      ⟨8103, 8119, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_194 :
    b6r2a_03bab_odBoxOk 3
      ⟨8119, 8135, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_195 :
    b6r2a_03bab_odBoxOk 3
      ⟨8135, 8151, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_196 :
    b6r2a_03bab_odBoxOk 3
      ⟨8151, 8167, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_197 :
    b6r2a_03bab_odBoxOk 3
      ⟨8167, 8183, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_198 :
    b6r2a_03bab_odBoxOk 3
      ⟨8183, 8199, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_199 :
    b6r2a_03bab_odBoxOk 3
      ⟨8199, 8215, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_200 :
    b6r2a_03bab_odBoxOk 3
      ⟨8215, 8231, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_201 :
    b6r2a_03bab_odBoxOk 3
      ⟨8231, 8247, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_202 :
    b6r2a_03bab_odBoxOk 3
      ⟨8247, 8263, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_203 :
    b6r2a_03bab_odBoxOk 3
      ⟨8263, 8279, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_204 :
    b6r2a_03bab_odBoxOk 3
      ⟨8279, 8295, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_205 :
    b6r2a_03bab_odBoxOk 3
      ⟨8295, 8311, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_206 :
    b6r2a_03bab_odBoxOk 3
      ⟨8311, 8327, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_207 :
    b6r2a_03bab_odBoxOk 3
      ⟨8327, 8343, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_208 :
    b6r2a_03bab_odBoxOk 3
      ⟨8343, 8359, 1024, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_209 :
    b6r2a_03bab_odBoxOk 3
      ⟨8359, 8367, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_210 :
    b6r2a_03bab_odBoxOk 3
      ⟨8367, 8375, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_211 :
    b6r2a_03bab_odBoxOk 3
      ⟨8375, 8383, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_212 :
    b6r2a_03bab_odBoxOk 3
      ⟨8383, 8391, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_213 :
    b6r2a_03bab_odBoxOk 3
      ⟨8391, 8399, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_214 :
    b6r2a_03bab_odBoxOk 3
      ⟨8399, 8407, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_215 :
    b6r2a_03bab_odBoxOk 3
      ⟨8407, 8415, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_216 :
    b6r2a_03bab_odBoxOk 3
      ⟨8415, 8423, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_217 :
    b6r2a_03bab_odBoxOk 3
      ⟨8423, 8431, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_218 :
    b6r2a_03bab_odBoxOk 3
      ⟨8431, 8439, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_219 :
    b6r2a_03bab_odBoxOk 3
      ⟨8439, 8447, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_220 :
    b6r2a_03bab_odBoxOk 3
      ⟨8447, 8455, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_221 :
    b6r2a_03bab_odBoxOk 3
      ⟨8455, 8463, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_222 :
    b6r2a_03bab_odBoxOk 3
      ⟨8463, 8471, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_223 :
    b6r2a_03bab_odBoxOk 3
      ⟨8471, 8479, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_224 :
    b6r2a_03bab_odBoxOk 3
      ⟨8479, 8487, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_225 :
    b6r2a_03bab_odBoxOk 3
      ⟨8487, 8495, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_226 :
    b6r2a_03bab_odBoxOk 3
      ⟨8495, 8511, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_227 :
    b6r2a_03bab_odBoxOk 3
      ⟨8511, 8527, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_228 :
    b6r2a_03bab_odBoxOk 3
      ⟨8527, 8543, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_229 :
    b6r2a_03bab_odBoxOk 3
      ⟨8543, 8559, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_230 :
    b6r2a_03bab_odBoxOk 3
      ⟨8559, 8575, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_231 :
    b6r2a_03bab_odBoxOk 3
      ⟨8575, 8591, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_232 :
    b6r2a_03bab_odBoxOk 3
      ⟨8591, 8607, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_233 :
    b6r2a_03bab_odBoxOk 3
      ⟨8607, 8623, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_234 :
    b6r2a_03bab_odBoxOk 3
      ⟨8623, 8639, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_235 :
    b6r2a_03bab_odBoxOk 3
      ⟨8639, 8655, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_236 :
    b6r2a_03bab_odBoxOk 3
      ⟨8655, 8671, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_237 :
    b6r2a_03bab_odBoxOk 3
      ⟨8671, 8687, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_238 :
    b6r2a_03bab_odBoxOk 3
      ⟨8687, 8703, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_239 :
    b6r2a_03bab_odBoxOk 3
      ⟨8703, 8719, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_240 :
    b6r2a_03bab_odBoxOk 3
      ⟨8719, 8735, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_241 :
    b6r2a_03bab_odBoxOk 3
      ⟨8735, 8751, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_242 :
    b6r2a_03bab_odBoxOk 3
      ⟨8751, 8767, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_243 :
    b6r2a_03bab_odBoxOk 3
      ⟨8767, 8799, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_244 :
    b6r2a_03bab_odBoxOk 3
      ⟨8799, 8831, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_245 :
    b6r2a_03bab_odBoxOk 3
      ⟨8831, 8863, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_246 :
    b6r2a_03bab_odBoxOk 3
      ⟨8863, 8895, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_247 :
    b6r2a_03bab_odBoxOk 3
      ⟨8895, 8927, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_248 :
    b6r2a_03bab_odBoxOk 3
      ⟨8927, 8959, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_249 :
    b6r2a_03bab_odBoxOk 3
      ⟨8959, 8991, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_250 :
    b6r2a_03bab_odBoxOk 3
      ⟨8991, 9023, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_251 :
    b6r2a_03bab_odBoxOk 3
      ⟨9023, 9055, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_252 :
    b6r2a_03bab_odBoxOk 3
      ⟨9055, 9087, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_253 :
    b6r2a_03bab_odBoxOk 3
      ⟨9087, 9119, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_254 :
    b6r2a_03bab_odBoxOk 3
      ⟨9119, 9151, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_255 :
    b6r2a_03bab_odBoxOk 3
      ⟨9151, 9183, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_256 :
    b6r2a_03bab_odBoxOk 3
      ⟨9183, 9215, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_257 :
    b6r2a_03bab_odBoxOk 3
      ⟨9215, 9247, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_258 :
    b6r2a_03bab_odBoxOk 3
      ⟨9247, 9279, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_259 :
    b6r2a_03bab_odBoxOk 3
      ⟨9279, 9343, 1024, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_260 :
    b6r2a_03bab_odBoxOk 3
      ⟨9343, 9407, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_261 :
    b6r2a_03bab_odBoxOk 3
      ⟨9407, 9471, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_262 :
    b6r2a_03bab_odBoxOk 3
      ⟨9471, 9535, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_263 :
    b6r2a_03bab_odBoxOk 3
      ⟨9535, 9599, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_264 :
    b6r2a_03bab_odBoxOk 3
      ⟨9599, 9663, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_265 :
    b6r2a_03bab_odBoxOk 3
      ⟨9663, 9727, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_266 :
    b6r2a_03bab_odBoxOk 3
      ⟨9727, 9791, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_267 :
    b6r2a_03bab_odBoxOk 3
      ⟨9791, 9855, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_268 :
    b6r2a_03bab_odBoxOk 3
      ⟨9855, 9919, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_269 :
    b6r2a_03bab_odBoxOk 3
      ⟨9919, 9983, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_270 :
    b6r2a_03bab_odBoxOk 3
      ⟨9983, 10047, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_271 :
    b6r2a_03bab_odBoxOk 3
      ⟨10047, 10111, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_272 :
    b6r2a_03bab_odBoxOk 3
      ⟨10111, 10175, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_273 :
    b6r2a_03bab_odBoxOk 3
      ⟨10175, 10239, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_274 :
    b6r2a_03bab_odBoxOk 3
      ⟨10239, 10303, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_275 :
    b6r2a_03bab_odBoxOk 3
      ⟨10303, 10367, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_276 :
    b6r2a_03bab_odBoxOk 3
      ⟨10367, 10495, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_277 :
    b6r2a_03bab_odBoxOk 3
      ⟨10495, 10623, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_278 :
    b6r2a_03bab_odBoxOk 3
      ⟨10623, 10751, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_279 :
    b6r2a_03bab_odBoxOk 3
      ⟨10751, 10879, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_280 :
    b6r2a_03bab_odBoxOk 3
      ⟨10879, 11007, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_281 :
    b6r2a_03bab_odBoxOk 3
      ⟨11007, 11135, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_282 :
    b6r2a_03bab_odBoxOk 3
      ⟨11135, 11263, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_283 :
    b6r2a_03bab_odBoxOk 3
      ⟨11263, 11391, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_284 :
    b6r2a_03bab_odBoxOk 3
      ⟨11391, 11519, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_285 :
    b6r2a_03bab_odBoxOk 3
      ⟨11519, 11647, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_286 :
    b6r2a_03bab_odBoxOk 3
      ⟨11647, 11775, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_287 :
    b6r2a_03bab_odBoxOk 3
      ⟨11775, 11903, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_288 :
    b6r2a_03bab_odBoxOk 3
      ⟨11903, 12031, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_289 :
    b6r2a_03bab_odBoxOk 3
      ⟨12031, 12159, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_290 :
    b6r2a_03bab_odBoxOk 3
      ⟨12159, 12287, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_291 :
    b6r2a_03bab_odBoxOk 3
      ⟨12287, 12415, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_292 :
    b6r2a_03bab_odBoxOk 3
      ⟨12415, 12671, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_293 :
    b6r2a_03bab_odBoxOk 3
      ⟨12671, 12927, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_294 :
    b6r2a_03bab_odBoxOk 3
      ⟨12927, 13183, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_295 :
    b6r2a_03bab_odBoxOk 3
      ⟨13183, 13439, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_296 :
    b6r2a_03bab_odBoxOk 3
      ⟨13439, 13695, 1024, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_297 :
    b6r2a_03bab_odBoxOk 3
      ⟨13695, 13951, 1024, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_298 :
    b6r2a_03bab_odBoxOk 3
      ⟨13951, 14207, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_299 :
    b6r2a_03bab_odBoxOk 3
      ⟨14207, 14463, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_300 :
    b6r2a_03bab_odBoxOk 3
      ⟨14463, 14719, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_301 :
    b6r2a_03bab_odBoxOk 3
      ⟨14719, 14975, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_302 :
    b6r2a_03bab_odBoxOk 3
      ⟨14975, 15231, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_303 :
    b6r2a_03bab_odBoxOk 3
      ⟨15231, 15487, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_304 :
    b6r2a_03bab_odBoxOk 3
      ⟨15487, 15743, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_305 :
    b6r2a_03bab_odBoxOk 3
      ⟨15743, 15999, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_306 :
    b6r2a_03bab_odBoxOk 3
      ⟨15999, 16255, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_307 :
    b6r2a_03bab_odBoxOk 3
      ⟨16255, 16511, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_308 :
    b6r2a_03bab_odBoxOk 3
      ⟨16511, 17023, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_309 :
    b6r2a_03bab_odBoxOk 3
      ⟨17023, 17535, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_310 :
    b6r2a_03bab_odBoxOk 3
      ⟨17535, 18047, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_311 :
    b6r2a_03bab_odBoxOk 3
      ⟨18047, 18559, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_312 :
    b6r2a_03bab_odBoxOk 3
      ⟨18559, 19071, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_313 :
    b6r2a_03bab_odBoxOk 3
      ⟨19071, 19583, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_314 :
    b6r2a_03bab_odBoxOk 3
      ⟨19583, 20095, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_315 :
    b6r2a_03bab_odBoxOk 3
      ⟨20095, 20607, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_316 :
    b6r2a_03bab_odBoxOk 3
      ⟨20607, 21119, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_317 :
    b6r2a_03bab_odBoxOk 3
      ⟨21119, 21631, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_318 :
    b6r2a_03bab_odBoxOk 3
      ⟨21631, 22143, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_319 :
    b6r2a_03bab_odBoxOk 3
      ⟨22143, 22655, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_320 :
    b6r2a_03bab_odBoxOk 3
      ⟨22655, 23167, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_321 :
    b6r2a_03bab_odBoxOk 3
      ⟨23167, 23679, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_322 :
    b6r2a_03bab_odBoxOk 3
      ⟨23679, 24191, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_323 :
    b6r2a_03bab_odBoxOk 3
      ⟨24191, 24703, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_324 :
    b6r2a_03bab_odBoxOk 3
      ⟨24703, 25727, 1024, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_325 :
    b6r2a_03bab_odBoxOk 3
      ⟨25727, 26751, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_326 :
    b6r2a_03bab_odBoxOk 3
      ⟨26751, 27775, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_327 :
    b6r2a_03bab_odBoxOk 3
      ⟨27775, 28799, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_328 :
    b6r2a_03bab_odBoxOk 3
      ⟨28799, 29823, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_329 :
    b6r2a_03bab_odBoxOk 3
      ⟨29823, 30847, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_330 :
    b6r2a_03bab_odBoxOk 3
      ⟨30847, 31871, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_331 :
    b6r2a_03bab_odBoxOk 3
      ⟨31871, 32895, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_332 :
    b6r2a_03bab_odBoxOk 3
      ⟨32895, 33919, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_333 :
    b6r2a_03bab_odBoxOk 3
      ⟨33919, 34943, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_334 :
    b6r2a_03bab_odBoxOk 3
      ⟨34943, 35967, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_335 :
    b6r2a_03bab_odBoxOk 3
      ⟨35967, 36991, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_336 :
    b6r2a_03bab_odBoxOk 3
      ⟨36991, 38015, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_337 :
    b6r2a_03bab_odBoxOk 3
      ⟨38015, 39039, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_338 :
    b6r2a_03bab_odBoxOk 3
      ⟨39039, 40063, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_339 :
    b6r2a_03bab_odBoxOk 3
      ⟨40063, 41087, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_340 :
    b6r2a_03bab_odBoxOk 3
      ⟨41087, 42111, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_341 :
    b6r2a_03bab_odBoxOk 3
      ⟨42111, 44159, 1024, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_342 :
    b6r2a_03bab_odBoxOk 3
      ⟨44159, 46207, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_343 :
    b6r2a_03bab_odBoxOk 3
      ⟨92414, 95359, 2048, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_344 :
    b6r2a_03bab_odBoxOk 3
      ⟨95359, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bab_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bab_pPos b6r2a_03bab_pNeg b6r2a_03bab_pPosCol b6r2a_03bab_pNegCol
      41409 41416 111840 111860 80000 3
      48 1
      4767 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bab_pPos b6r2a_03bab_pNeg b6r2a_03bab_pPosCol b6r2a_03bab_pNegCol
      41409 41416 111840 111860 80000 3
      48 1
      4 1 (b6r2a_03bab_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_59 <|
  hr
private theorem b6r2a_03bab_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bab_pPos b6r2a_03bab_pNeg b6r2a_03bab_pPosCol b6r2a_03bab_pNegCol
      41409 41416 111840 111860 80000 3
      48 1
      5879 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bab_pPos b6r2a_03bab_pNeg b6r2a_03bab_pPosCol b6r2a_03bab_pNegCol
      41409 41416 111840 111860 80000 3
      48 1
      4767 1024 (b6r2a_03bab_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_119 <|
  hr
private theorem b6r2a_03bab_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bab_pPos b6r2a_03bab_pNeg b6r2a_03bab_pPosCol b6r2a_03bab_pNegCol
      41409 41416 111840 111860 80000 3
      48 1
      7799 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bab_pPos b6r2a_03bab_pNeg b6r2a_03bab_pPosCol b6r2a_03bab_pNegCol
      41409 41416 111840 111860 80000 3
      48 1
      5879 1024 (b6r2a_03bab_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_179 <|
  hr
private theorem b6r2a_03bab_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bab_pPos b6r2a_03bab_pNeg b6r2a_03bab_pPosCol b6r2a_03bab_pNegCol
      41409 41416 111840 111860 80000 3
      48 1
      8719 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bab_pPos b6r2a_03bab_pNeg b6r2a_03bab_pPosCol b6r2a_03bab_pNegCol
      41409 41416 111840 111860 80000 3
      48 1
      7799 1024 (b6r2a_03bab_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_239 <|
  hr
private theorem b6r2a_03bab_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bab_pPos b6r2a_03bab_pNeg b6r2a_03bab_pPosCol b6r2a_03bab_pNegCol
      41409 41416 111840 111860 80000 3
      48 1
      14463 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bab_pPos b6r2a_03bab_pNeg b6r2a_03bab_pPosCol b6r2a_03bab_pNegCol
      41409 41416 111840 111860 80000 3
      48 1
      8719 1024 (b6r2a_03bab_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_299 <|
  hr
private theorem b6r2a_03bab_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bab_pPos b6r2a_03bab_pNeg b6r2a_03bab_pPosCol b6r2a_03bab_pNegCol
      41409 41416 111840 111860 80000 3
      48 1
      14463 1024 b6r2a_03bab_od3_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bab_od3_344 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2a_03bab_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bab_pPos b6r2a_03bab_pNeg b6r2a_03bab_pPosCol b6r2a_03bab_pNegCol
      41409 41416 111840 111860 80000 3
      48 1
      4 1 b6r2a_03bab_od3_boxes = true :=
  b6r2a_03bab_od3_ok_s0 <|
  b6r2a_03bab_od3_ok_s1 <|
  b6r2a_03bab_od3_ok_s2 <|
  b6r2a_03bab_od3_ok_s3 <|
  b6r2a_03bab_od3_ok_s4 <|
  b6r2a_03bab_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
