/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AZ00bbCore

/-!
# Mixed Odd Chunk 3 for `[0.5176,0.5177]x[1.397875,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r2az_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2az_00bb_od3_0 :
    b6r2az_00bb_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_1 :
    b6r2az_00bb_odBoxOk 3
      ⟨257, 259, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_2 :
    b6r2az_00bb_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_3 :
    b6r2az_00bb_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_4 :
    b6r2az_00bb_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_5 :
    b6r2az_00bb_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_6 :
    b6r2az_00bb_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_7 :
    b6r2az_00bb_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_8 :
    b6r2az_00bb_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_9 :
    b6r2az_00bb_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_10 :
    b6r2az_00bb_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_11 :
    b6r2az_00bb_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_12 :
    b6r2az_00bb_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_13 :
    b6r2az_00bb_odBoxOk 3
      ⟨281, 283, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_14 :
    b6r2az_00bb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_15 :
    b6r2az_00bb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_16 :
    b6r2az_00bb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_17 :
    b6r2az_00bb_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_18 :
    b6r2az_00bb_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_19 :
    b6r2az_00bb_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_20 :
    b6r2az_00bb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_21 :
    b6r2az_00bb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_22 :
    b6r2az_00bb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_23 :
    b6r2az_00bb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_24 :
    b6r2az_00bb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_25 :
    b6r2az_00bb_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_26 :
    b6r2az_00bb_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_27 :
    b6r2az_00bb_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_28 :
    b6r2az_00bb_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_29 :
    b6r2az_00bb_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_30 :
    b6r2az_00bb_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_31 :
    b6r2az_00bb_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_32 :
    b6r2az_00bb_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_33 :
    b6r2az_00bb_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_34 :
    b6r2az_00bb_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_35 :
    b6r2az_00bb_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_36 :
    b6r2az_00bb_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_37 :
    b6r2az_00bb_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_38 :
    b6r2az_00bb_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_39 :
    b6r2az_00bb_odBoxOk 3
      ⟨1183, 1184, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_40 :
    b6r2az_00bb_odBoxOk 3
      ⟨2368, 2369, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_41 :
    b6r2az_00bb_odBoxOk 3
      ⟨2369, 2370, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_42 :
    b6r2az_00bb_odBoxOk 3
      ⟨2370, 2371, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_43 :
    b6r2az_00bb_odBoxOk 3
      ⟨2371, 2372, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_44 :
    b6r2az_00bb_odBoxOk 3
      ⟨2372, 2373, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_45 :
    b6r2az_00bb_odBoxOk 3
      ⟨2373, 2374, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_46 :
    b6r2az_00bb_odBoxOk 3
      ⟨2374, 2375, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_47 :
    b6r2az_00bb_odBoxOk 3
      ⟨2375, 2376, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_48 :
    b6r2az_00bb_odBoxOk 3
      ⟨4752, 4753, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_49 :
    b6r2az_00bb_odBoxOk 3
      ⟨4753, 4754, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_50 :
    b6r2az_00bb_odBoxOk 3
      ⟨4754, 4755, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_51 :
    b6r2az_00bb_odBoxOk 3
      ⟨4755, 4756, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_52 :
    b6r2az_00bb_odBoxOk 3
      ⟨4756, 4757, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_53 :
    b6r2az_00bb_odBoxOk 3
      ⟨4757, 4758, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_54 :
    b6r2az_00bb_odBoxOk 3
      ⟨4758, 4759, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_55 :
    b6r2az_00bb_odBoxOk 3
      ⟨4759, 4761, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_56 :
    b6r2az_00bb_odBoxOk 3
      ⟨4761, 4763, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_57 :
    b6r2az_00bb_odBoxOk 3
      ⟨4763, 4765, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_58 :
    b6r2az_00bb_odBoxOk 3
      ⟨4765, 4767, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_59 :
    b6r2az_00bb_odBoxOk 3
      ⟨4767, 4769, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_60 :
    b6r2az_00bb_odBoxOk 3
      ⟨4769, 4771, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_61 :
    b6r2az_00bb_odBoxOk 3
      ⟨4771, 4773, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_62 :
    b6r2az_00bb_odBoxOk 3
      ⟨4773, 4777, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_63 :
    b6r2az_00bb_odBoxOk 3
      ⟨4777, 4781, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_64 :
    b6r2az_00bb_odBoxOk 3
      ⟨4781, 4785, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_65 :
    b6r2az_00bb_odBoxOk 3
      ⟨4785, 4789, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_66 :
    b6r2az_00bb_odBoxOk 3
      ⟨4789, 4793, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_67 :
    b6r2az_00bb_odBoxOk 3
      ⟨4793, 4797, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_68 :
    b6r2az_00bb_odBoxOk 3
      ⟨4797, 4801, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_69 :
    b6r2az_00bb_odBoxOk 3
      ⟨4801, 4805, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_70 :
    b6r2az_00bb_odBoxOk 3
      ⟨4805, 4813, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_71 :
    b6r2az_00bb_odBoxOk 3
      ⟨4813, 4821, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_72 :
    b6r2az_00bb_odBoxOk 3
      ⟨4821, 4829, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_73 :
    b6r2az_00bb_odBoxOk 3
      ⟨4829, 4837, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_74 :
    b6r2az_00bb_odBoxOk 3
      ⟨4837, 4845, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_75 :
    b6r2az_00bb_odBoxOk 3
      ⟨4845, 4853, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_76 :
    b6r2az_00bb_odBoxOk 3
      ⟨4853, 4861, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_77 :
    b6r2az_00bb_odBoxOk 3
      ⟨4861, 4869, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_78 :
    b6r2az_00bb_odBoxOk 3
      ⟨4869, 4877, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_79 :
    b6r2az_00bb_odBoxOk 3
      ⟨4877, 4885, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_80 :
    b6r2az_00bb_odBoxOk 3
      ⟨4885, 4893, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_81 :
    b6r2az_00bb_odBoxOk 3
      ⟨4893, 4909, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_82 :
    b6r2az_00bb_odBoxOk 3
      ⟨4909, 4925, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_83 :
    b6r2az_00bb_odBoxOk 3
      ⟨4925, 4941, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_84 :
    b6r2az_00bb_odBoxOk 3
      ⟨4941, 4957, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_85 :
    b6r2az_00bb_odBoxOk 3
      ⟨4957, 4973, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_86 :
    b6r2az_00bb_odBoxOk 3
      ⟨4973, 4989, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_87 :
    b6r2az_00bb_odBoxOk 3
      ⟨4989, 5005, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_88 :
    b6r2az_00bb_odBoxOk 3
      ⟨5005, 5021, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_89 :
    b6r2az_00bb_odBoxOk 3
      ⟨5021, 5037, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_90 :
    b6r2az_00bb_odBoxOk 3
      ⟨5037, 5053, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_91 :
    b6r2az_00bb_odBoxOk 3
      ⟨5053, 5069, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_92 :
    b6r2az_00bb_odBoxOk 3
      ⟨5069, 5085, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_93 :
    b6r2az_00bb_odBoxOk 3
      ⟨5085, 5101, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_94 :
    b6r2az_00bb_odBoxOk 3
      ⟨5101, 5117, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_95 :
    b6r2az_00bb_odBoxOk 3
      ⟨5117, 5149, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_96 :
    b6r2az_00bb_odBoxOk 3
      ⟨5149, 5181, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_97 :
    b6r2az_00bb_odBoxOk 3
      ⟨5181, 5213, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_98 :
    b6r2az_00bb_odBoxOk 3
      ⟨5213, 5245, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_99 :
    b6r2az_00bb_odBoxOk 3
      ⟨5245, 5277, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_100 :
    b6r2az_00bb_odBoxOk 3
      ⟨5277, 5309, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_101 :
    b6r2az_00bb_odBoxOk 3
      ⟨5309, 5341, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_102 :
    b6r2az_00bb_odBoxOk 3
      ⟨5341, 5373, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_103 :
    b6r2az_00bb_odBoxOk 3
      ⟨5373, 5405, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_104 :
    b6r2az_00bb_odBoxOk 3
      ⟨5405, 5437, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_105 :
    b6r2az_00bb_odBoxOk 3
      ⟨5437, 5469, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_106 :
    b6r2az_00bb_odBoxOk 3
      ⟨5469, 5501, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_107 :
    b6r2az_00bb_odBoxOk 3
      ⟨5501, 5533, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_108 :
    b6r2az_00bb_odBoxOk 3
      ⟨5533, 5565, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_109 :
    b6r2az_00bb_odBoxOk 3
      ⟨5565, 5597, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_110 :
    b6r2az_00bb_odBoxOk 3
      ⟨5597, 5629, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_111 :
    b6r2az_00bb_odBoxOk 3
      ⟨5629, 5661, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_112 :
    b6r2az_00bb_odBoxOk 3
      ⟨5661, 5693, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_113 :
    b6r2az_00bb_odBoxOk 3
      ⟨5693, 5725, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_114 :
    b6r2az_00bb_odBoxOk 3
      ⟨5725, 5757, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_115 :
    b6r2az_00bb_odBoxOk 3
      ⟨5757, 5789, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_116 :
    b6r2az_00bb_odBoxOk 3
      ⟨5789, 5821, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_117 :
    b6r2az_00bb_odBoxOk 3
      ⟨5821, 5853, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_118 :
    b6r2az_00bb_odBoxOk 3
      ⟨5853, 5885, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_119 :
    b6r2az_00bb_odBoxOk 3
      ⟨5885, 5917, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_120 :
    b6r2az_00bb_odBoxOk 3
      ⟨5917, 5949, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_121 :
    b6r2az_00bb_odBoxOk 3
      ⟨5949, 5981, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_122 :
    b6r2az_00bb_odBoxOk 3
      ⟨5981, 6013, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_123 :
    b6r2az_00bb_odBoxOk 3
      ⟨6013, 6045, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_124 :
    b6r2az_00bb_odBoxOk 3
      ⟨6045, 6077, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_125 :
    b6r2az_00bb_odBoxOk 3
      ⟨6077, 6109, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_126 :
    b6r2az_00bb_odBoxOk 3
      ⟨6109, 6141, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_127 :
    b6r2az_00bb_odBoxOk 3
      ⟨6141, 6173, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_128 :
    b6r2az_00bb_odBoxOk 3
      ⟨6173, 6205, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_129 :
    b6r2az_00bb_odBoxOk 3
      ⟨6205, 6237, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_130 :
    b6r2az_00bb_odBoxOk 3
      ⟨6237, 6269, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_131 :
    b6r2az_00bb_odBoxOk 3
      ⟨6269, 6301, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_132 :
    b6r2az_00bb_odBoxOk 3
      ⟨6301, 6333, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_133 :
    b6r2az_00bb_odBoxOk 3
      ⟨6333, 6365, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_134 :
    b6r2az_00bb_odBoxOk 3
      ⟨6365, 6397, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_135 :
    b6r2az_00bb_odBoxOk 3
      ⟨6397, 6429, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_136 :
    b6r2az_00bb_odBoxOk 3
      ⟨6429, 6461, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_137 :
    b6r2az_00bb_odBoxOk 3
      ⟨6461, 6493, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_138 :
    b6r2az_00bb_odBoxOk 3
      ⟨6493, 6525, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_139 :
    b6r2az_00bb_odBoxOk 3
      ⟨6525, 6557, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_140 :
    b6r2az_00bb_odBoxOk 3
      ⟨6557, 6589, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_141 :
    b6r2az_00bb_odBoxOk 3
      ⟨6589, 6621, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_142 :
    b6r2az_00bb_odBoxOk 3
      ⟨6621, 6653, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_143 :
    b6r2az_00bb_odBoxOk 3
      ⟨6653, 6685, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_144 :
    b6r2az_00bb_odBoxOk 3
      ⟨6685, 6717, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_145 :
    b6r2az_00bb_odBoxOk 3
      ⟨6717, 6749, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_146 :
    b6r2az_00bb_odBoxOk 3
      ⟨6749, 6781, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_147 :
    b6r2az_00bb_odBoxOk 3
      ⟨6781, 6813, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_148 :
    b6r2az_00bb_odBoxOk 3
      ⟨6813, 6845, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_149 :
    b6r2az_00bb_odBoxOk 3
      ⟨6845, 6877, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_150 :
    b6r2az_00bb_odBoxOk 3
      ⟨6877, 6909, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_151 :
    b6r2az_00bb_odBoxOk 3
      ⟨6909, 6941, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_152 :
    b6r2az_00bb_odBoxOk 3
      ⟨6941, 6973, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_153 :
    b6r2az_00bb_odBoxOk 3
      ⟨6973, 7005, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_154 :
    b6r2az_00bb_odBoxOk 3
      ⟨7005, 7037, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_155 :
    b6r2az_00bb_odBoxOk 3
      ⟨7037, 7069, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_156 :
    b6r2az_00bb_odBoxOk 3
      ⟨7069, 7101, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_157 :
    b6r2az_00bb_odBoxOk 3
      ⟨7101, 7133, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_158 :
    b6r2az_00bb_odBoxOk 3
      ⟨7133, 7165, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_159 :
    b6r2az_00bb_odBoxOk 3
      ⟨7165, 7197, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_160 :
    b6r2az_00bb_odBoxOk 3
      ⟨7197, 7229, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_161 :
    b6r2az_00bb_odBoxOk 3
      ⟨7229, 7261, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_162 :
    b6r2az_00bb_odBoxOk 3
      ⟨7261, 7293, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_163 :
    b6r2az_00bb_odBoxOk 3
      ⟨7293, 7325, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_164 :
    b6r2az_00bb_odBoxOk 3
      ⟨7325, 7357, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_165 :
    b6r2az_00bb_odBoxOk 3
      ⟨7357, 7389, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_166 :
    b6r2az_00bb_odBoxOk 3
      ⟨7389, 7421, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_167 :
    b6r2az_00bb_odBoxOk 3
      ⟨7421, 7453, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_168 :
    b6r2az_00bb_odBoxOk 3
      ⟨7453, 7485, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_169 :
    b6r2az_00bb_odBoxOk 3
      ⟨7485, 7517, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_170 :
    b6r2az_00bb_odBoxOk 3
      ⟨7517, 7549, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_171 :
    b6r2az_00bb_odBoxOk 3
      ⟨7549, 7581, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_172 :
    b6r2az_00bb_odBoxOk 3
      ⟨7581, 7613, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_173 :
    b6r2az_00bb_odBoxOk 3
      ⟨7613, 7645, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_174 :
    b6r2az_00bb_odBoxOk 3
      ⟨7645, 7677, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_175 :
    b6r2az_00bb_odBoxOk 3
      ⟨7677, 7709, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_176 :
    b6r2az_00bb_odBoxOk 3
      ⟨7709, 7741, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_177 :
    b6r2az_00bb_odBoxOk 3
      ⟨7741, 7773, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_178 :
    b6r2az_00bb_odBoxOk 3
      ⟨7773, 7805, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_179 :
    b6r2az_00bb_odBoxOk 3
      ⟨7805, 7837, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_180 :
    b6r2az_00bb_odBoxOk 3
      ⟨7837, 7869, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_181 :
    b6r2az_00bb_odBoxOk 3
      ⟨7869, 7901, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_182 :
    b6r2az_00bb_odBoxOk 3
      ⟨7901, 7933, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_183 :
    b6r2az_00bb_odBoxOk 3
      ⟨7933, 7965, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_184 :
    b6r2az_00bb_odBoxOk 3
      ⟨7965, 7997, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_185 :
    b6r2az_00bb_odBoxOk 3
      ⟨7997, 8013, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_186 :
    b6r2az_00bb_odBoxOk 3
      ⟨8013, 8029, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_187 :
    b6r2az_00bb_odBoxOk 3
      ⟨8029, 8045, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_188 :
    b6r2az_00bb_odBoxOk 3
      ⟨8045, 8061, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_189 :
    b6r2az_00bb_odBoxOk 3
      ⟨8061, 8077, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_190 :
    b6r2az_00bb_odBoxOk 3
      ⟨8077, 8093, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_191 :
    b6r2az_00bb_odBoxOk 3
      ⟨8093, 8109, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_192 :
    b6r2az_00bb_odBoxOk 3
      ⟨8109, 8125, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_193 :
    b6r2az_00bb_odBoxOk 3
      ⟨8125, 8141, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_194 :
    b6r2az_00bb_odBoxOk 3
      ⟨8141, 8157, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_195 :
    b6r2az_00bb_odBoxOk 3
      ⟨8157, 8173, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_196 :
    b6r2az_00bb_odBoxOk 3
      ⟨8173, 8189, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_197 :
    b6r2az_00bb_odBoxOk 3
      ⟨8189, 8205, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_198 :
    b6r2az_00bb_odBoxOk 3
      ⟨8205, 8221, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_199 :
    b6r2az_00bb_odBoxOk 3
      ⟨8221, 8237, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_200 :
    b6r2az_00bb_odBoxOk 3
      ⟨8237, 8253, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_201 :
    b6r2az_00bb_odBoxOk 3
      ⟨8253, 8269, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_202 :
    b6r2az_00bb_odBoxOk 3
      ⟨8269, 8285, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_203 :
    b6r2az_00bb_odBoxOk 3
      ⟨8285, 8301, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_204 :
    b6r2az_00bb_odBoxOk 3
      ⟨8301, 8317, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_205 :
    b6r2az_00bb_odBoxOk 3
      ⟨8317, 8333, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_206 :
    b6r2az_00bb_odBoxOk 3
      ⟨8333, 8349, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_207 :
    b6r2az_00bb_odBoxOk 3
      ⟨8349, 8365, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_208 :
    b6r2az_00bb_odBoxOk 3
      ⟨8365, 8381, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_209 :
    b6r2az_00bb_odBoxOk 3
      ⟨8381, 8389, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_210 :
    b6r2az_00bb_odBoxOk 3
      ⟨8389, 8397, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_211 :
    b6r2az_00bb_odBoxOk 3
      ⟨8397, 8405, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_212 :
    b6r2az_00bb_odBoxOk 3
      ⟨8405, 8413, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_213 :
    b6r2az_00bb_odBoxOk 3
      ⟨8413, 8421, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_214 :
    b6r2az_00bb_odBoxOk 3
      ⟨8421, 8429, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_215 :
    b6r2az_00bb_odBoxOk 3
      ⟨8429, 8437, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_216 :
    b6r2az_00bb_odBoxOk 3
      ⟨8437, 8445, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_217 :
    b6r2az_00bb_odBoxOk 3
      ⟨8445, 8453, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_218 :
    b6r2az_00bb_odBoxOk 3
      ⟨8453, 8461, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_219 :
    b6r2az_00bb_odBoxOk 3
      ⟨8461, 8469, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_220 :
    b6r2az_00bb_odBoxOk 3
      ⟨8469, 8485, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_221 :
    b6r2az_00bb_odBoxOk 3
      ⟨8485, 8501, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_222 :
    b6r2az_00bb_odBoxOk 3
      ⟨8501, 8517, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_223 :
    b6r2az_00bb_odBoxOk 3
      ⟨8517, 8533, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_224 :
    b6r2az_00bb_odBoxOk 3
      ⟨8533, 8549, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_225 :
    b6r2az_00bb_odBoxOk 3
      ⟨8549, 8565, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_226 :
    b6r2az_00bb_odBoxOk 3
      ⟨8565, 8581, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_227 :
    b6r2az_00bb_odBoxOk 3
      ⟨8581, 8597, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_228 :
    b6r2az_00bb_odBoxOk 3
      ⟨8597, 8613, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_229 :
    b6r2az_00bb_odBoxOk 3
      ⟨8613, 8629, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_230 :
    b6r2az_00bb_odBoxOk 3
      ⟨8629, 8645, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_231 :
    b6r2az_00bb_odBoxOk 3
      ⟨8645, 8661, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_232 :
    b6r2az_00bb_odBoxOk 3
      ⟨8661, 8677, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_233 :
    b6r2az_00bb_odBoxOk 3
      ⟨8677, 8693, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_234 :
    b6r2az_00bb_odBoxOk 3
      ⟨8693, 8709, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_235 :
    b6r2az_00bb_odBoxOk 3
      ⟨8709, 8725, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_236 :
    b6r2az_00bb_odBoxOk 3
      ⟨8725, 8741, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_237 :
    b6r2az_00bb_odBoxOk 3
      ⟨8741, 8757, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_238 :
    b6r2az_00bb_odBoxOk 3
      ⟨8757, 8789, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_239 :
    b6r2az_00bb_odBoxOk 3
      ⟨8789, 8821, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_240 :
    b6r2az_00bb_odBoxOk 3
      ⟨8821, 8853, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_241 :
    b6r2az_00bb_odBoxOk 3
      ⟨8853, 8885, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_242 :
    b6r2az_00bb_odBoxOk 3
      ⟨8885, 8917, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_243 :
    b6r2az_00bb_odBoxOk 3
      ⟨8917, 8949, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_244 :
    b6r2az_00bb_odBoxOk 3
      ⟨8949, 8981, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_245 :
    b6r2az_00bb_odBoxOk 3
      ⟨8981, 9013, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_246 :
    b6r2az_00bb_odBoxOk 3
      ⟨9013, 9045, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_247 :
    b6r2az_00bb_odBoxOk 3
      ⟨9045, 9077, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_248 :
    b6r2az_00bb_odBoxOk 3
      ⟨9077, 9109, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_249 :
    b6r2az_00bb_odBoxOk 3
      ⟨9109, 9141, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_250 :
    b6r2az_00bb_odBoxOk 3
      ⟨9141, 9173, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_251 :
    b6r2az_00bb_odBoxOk 3
      ⟨9173, 9205, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_252 :
    b6r2az_00bb_odBoxOk 3
      ⟨9205, 9237, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_253 :
    b6r2az_00bb_odBoxOk 3
      ⟨9237, 9269, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_254 :
    b6r2az_00bb_odBoxOk 3
      ⟨9269, 9301, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_255 :
    b6r2az_00bb_odBoxOk 3
      ⟨9301, 9365, 1024, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_256 :
    b6r2az_00bb_odBoxOk 3
      ⟨9365, 9429, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_257 :
    b6r2az_00bb_odBoxOk 3
      ⟨9429, 9493, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_258 :
    b6r2az_00bb_odBoxOk 3
      ⟨9493, 9557, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_259 :
    b6r2az_00bb_odBoxOk 3
      ⟨9557, 9621, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_260 :
    b6r2az_00bb_odBoxOk 3
      ⟨9621, 9685, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_261 :
    b6r2az_00bb_odBoxOk 3
      ⟨9685, 9749, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_262 :
    b6r2az_00bb_odBoxOk 3
      ⟨9749, 9813, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_263 :
    b6r2az_00bb_odBoxOk 3
      ⟨9813, 9877, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_264 :
    b6r2az_00bb_odBoxOk 3
      ⟨9877, 9941, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_265 :
    b6r2az_00bb_odBoxOk 3
      ⟨9941, 10005, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_266 :
    b6r2az_00bb_odBoxOk 3
      ⟨10005, 10069, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_267 :
    b6r2az_00bb_odBoxOk 3
      ⟨10069, 10133, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_268 :
    b6r2az_00bb_odBoxOk 3
      ⟨10133, 10197, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_269 :
    b6r2az_00bb_odBoxOk 3
      ⟨10197, 10261, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_270 :
    b6r2az_00bb_odBoxOk 3
      ⟨10261, 10325, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_271 :
    b6r2az_00bb_odBoxOk 3
      ⟨10325, 10389, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_272 :
    b6r2az_00bb_odBoxOk 3
      ⟨10389, 10517, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_273 :
    b6r2az_00bb_odBoxOk 3
      ⟨10517, 10645, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_274 :
    b6r2az_00bb_odBoxOk 3
      ⟨10645, 10773, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_275 :
    b6r2az_00bb_odBoxOk 3
      ⟨10773, 10901, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_276 :
    b6r2az_00bb_odBoxOk 3
      ⟨10901, 11029, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_277 :
    b6r2az_00bb_odBoxOk 3
      ⟨11029, 11157, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_278 :
    b6r2az_00bb_odBoxOk 3
      ⟨11157, 11285, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_279 :
    b6r2az_00bb_odBoxOk 3
      ⟨11285, 11413, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_280 :
    b6r2az_00bb_odBoxOk 3
      ⟨11413, 11541, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_281 :
    b6r2az_00bb_odBoxOk 3
      ⟨11541, 11669, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_282 :
    b6r2az_00bb_odBoxOk 3
      ⟨11669, 11797, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_283 :
    b6r2az_00bb_odBoxOk 3
      ⟨11797, 11925, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_284 :
    b6r2az_00bb_odBoxOk 3
      ⟨11925, 12053, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_285 :
    b6r2az_00bb_odBoxOk 3
      ⟨12053, 12181, 1024, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_286 :
    b6r2az_00bb_odBoxOk 3
      ⟨12181, 12309, 1024, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_287 :
    b6r2az_00bb_odBoxOk 3
      ⟨12309, 12437, 1024, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_288 :
    b6r2az_00bb_odBoxOk 3
      ⟨12437, 12693, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_289 :
    b6r2az_00bb_odBoxOk 3
      ⟨12693, 12949, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_290 :
    b6r2az_00bb_odBoxOk 3
      ⟨12949, 13205, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_291 :
    b6r2az_00bb_odBoxOk 3
      ⟨13205, 13461, 1024, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_292 :
    b6r2az_00bb_odBoxOk 3
      ⟨13461, 13717, 1024, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_293 :
    b6r2az_00bb_odBoxOk 3
      ⟨13717, 13973, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_294 :
    b6r2az_00bb_odBoxOk 3
      ⟨13973, 14229, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_295 :
    b6r2az_00bb_odBoxOk 3
      ⟨14229, 14485, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_296 :
    b6r2az_00bb_odBoxOk 3
      ⟨14485, 14741, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_297 :
    b6r2az_00bb_odBoxOk 3
      ⟨14741, 14997, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_298 :
    b6r2az_00bb_odBoxOk 3
      ⟨14997, 15253, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_299 :
    b6r2az_00bb_odBoxOk 3
      ⟨15253, 15509, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_300 :
    b6r2az_00bb_odBoxOk 3
      ⟨15509, 15765, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_301 :
    b6r2az_00bb_odBoxOk 3
      ⟨15765, 16021, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_302 :
    b6r2az_00bb_odBoxOk 3
      ⟨16021, 16277, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_303 :
    b6r2az_00bb_odBoxOk 3
      ⟨16277, 16789, 1024, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_304 :
    b6r2az_00bb_odBoxOk 3
      ⟨16789, 17301, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_305 :
    b6r2az_00bb_odBoxOk 3
      ⟨17301, 17813, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_306 :
    b6r2az_00bb_odBoxOk 3
      ⟨17813, 18325, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_307 :
    b6r2az_00bb_odBoxOk 3
      ⟨18325, 18837, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_308 :
    b6r2az_00bb_odBoxOk 3
      ⟨18837, 19349, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_309 :
    b6r2az_00bb_odBoxOk 3
      ⟨19349, 19861, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_310 :
    b6r2az_00bb_odBoxOk 3
      ⟨19861, 20373, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_311 :
    b6r2az_00bb_odBoxOk 3
      ⟨20373, 20885, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_312 :
    b6r2az_00bb_odBoxOk 3
      ⟨20885, 21397, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_313 :
    b6r2az_00bb_odBoxOk 3
      ⟨21397, 21909, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_314 :
    b6r2az_00bb_odBoxOk 3
      ⟨21909, 22421, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_315 :
    b6r2az_00bb_odBoxOk 3
      ⟨22421, 22933, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_316 :
    b6r2az_00bb_odBoxOk 3
      ⟨22933, 23445, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_317 :
    b6r2az_00bb_odBoxOk 3
      ⟨23445, 23957, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_318 :
    b6r2az_00bb_odBoxOk 3
      ⟨23957, 24469, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_319 :
    b6r2az_00bb_odBoxOk 3
      ⟨24469, 25493, 1024, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_320 :
    b6r2az_00bb_odBoxOk 3
      ⟨25493, 26517, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_321 :
    b6r2az_00bb_odBoxOk 3
      ⟨26517, 27541, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_322 :
    b6r2az_00bb_odBoxOk 3
      ⟨27541, 28565, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_323 :
    b6r2az_00bb_odBoxOk 3
      ⟨28565, 29589, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_324 :
    b6r2az_00bb_odBoxOk 3
      ⟨29589, 30613, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_325 :
    b6r2az_00bb_odBoxOk 3
      ⟨30613, 31637, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_326 :
    b6r2az_00bb_odBoxOk 3
      ⟨31637, 32661, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_327 :
    b6r2az_00bb_odBoxOk 3
      ⟨32661, 33685, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_328 :
    b6r2az_00bb_odBoxOk 3
      ⟨33685, 34709, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_329 :
    b6r2az_00bb_odBoxOk 3
      ⟨34709, 35733, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_330 :
    b6r2az_00bb_odBoxOk 3
      ⟨35733, 36757, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_331 :
    b6r2az_00bb_odBoxOk 3
      ⟨36757, 37781, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_332 :
    b6r2az_00bb_odBoxOk 3
      ⟨37781, 38805, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_333 :
    b6r2az_00bb_odBoxOk 3
      ⟨38805, 39829, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_334 :
    b6r2az_00bb_odBoxOk 3
      ⟨39829, 40853, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_335 :
    b6r2az_00bb_odBoxOk 3
      ⟨40853, 41877, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_336 :
    b6r2az_00bb_odBoxOk 3
      ⟨41877, 42901, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_337 :
    b6r2az_00bb_odBoxOk 3
      ⟨42901, 44949, 1024, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_338 :
    b6r2az_00bb_odBoxOk 3
      ⟨44949, 46997, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_339 :
    b6r2az_00bb_odBoxOk 3
      ⟨46997, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00bb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 3
      48 1
      4769 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 3
      48 1
      4 1 (b6r2az_00bb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_59 <|
  hr
private theorem b6r2az_00bb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 3
      48 1
      5917 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 3
      48 1
      4769 1024 (b6r2az_00bb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_119 <|
  hr
private theorem b6r2az_00bb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 3
      48 1
      7837 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 3
      48 1
      5917 1024 (b6r2az_00bb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_179 <|
  hr
private theorem b6r2az_00bb_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 3
      48 1
      8821 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 3
      48 1
      7837 1024 (b6r2az_00bb_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_239 <|
  hr
private theorem b6r2az_00bb_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 3
      48 1
      15509 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 3
      48 1
      8821 1024 (b6r2az_00bb_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_299 <|
  hr
private theorem b6r2az_00bb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 3
      48 1
      15509 1024 b6r2az_00bb_od3_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2az_00bb_od3_339 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2az_00bb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00bb_pPos b6r2az_00bb_pNeg b6r2az_00bb_pPosCol b6r2az_00bb_pNegCol
      20704 20708 55915 55920 40000 3
      48 1
      4 1 b6r2az_00bb_od3_boxes = true :=
  b6r2az_00bb_od3_ok_s0 <|
  b6r2az_00bb_od3_ok_s1 <|
  b6r2az_00bb_od3_ok_s2 <|
  b6r2az_00bb_od3_ok_s3 <|
  b6r2az_00bb_od3_ok_s4 <|
  b6r2az_00bb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
