/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0304bbabaCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.388,1.388125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t03_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_04bbaba_od3_0 :
    m9t03_04bbaba_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_1 :
    m9t03_04bbaba_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_2 :
    m9t03_04bbaba_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_3 :
    m9t03_04bbaba_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_4 :
    m9t03_04bbaba_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_5 :
    m9t03_04bbaba_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_6 :
    m9t03_04bbaba_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_7 :
    m9t03_04bbaba_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_8 :
    m9t03_04bbaba_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_9 :
    m9t03_04bbaba_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_10 :
    m9t03_04bbaba_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_11 :
    m9t03_04bbaba_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_12 :
    m9t03_04bbaba_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_13 :
    m9t03_04bbaba_odBoxOk 3
      ⟨281, 283, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_14 :
    m9t03_04bbaba_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_15 :
    m9t03_04bbaba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_16 :
    m9t03_04bbaba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_17 :
    m9t03_04bbaba_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_18 :
    m9t03_04bbaba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_19 :
    m9t03_04bbaba_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_20 :
    m9t03_04bbaba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_21 :
    m9t03_04bbaba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_22 :
    m9t03_04bbaba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_23 :
    m9t03_04bbaba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_24 :
    m9t03_04bbaba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_25 :
    m9t03_04bbaba_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_26 :
    m9t03_04bbaba_odBoxOk 3
      ⟨583, 584, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_27 :
    m9t03_04bbaba_odBoxOk 3
      ⟨1168, 1169, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_28 :
    m9t03_04bbaba_odBoxOk 3
      ⟨1169, 1170, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_29 :
    m9t03_04bbaba_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_30 :
    m9t03_04bbaba_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_31 :
    m9t03_04bbaba_odBoxOk 3
      ⟨1172, 1173, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_32 :
    m9t03_04bbaba_odBoxOk 3
      ⟨1173, 1174, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_33 :
    m9t03_04bbaba_odBoxOk 3
      ⟨1174, 1175, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_34 :
    m9t03_04bbaba_odBoxOk 3
      ⟨1175, 1176, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_35 :
    m9t03_04bbaba_odBoxOk 3
      ⟨1176, 1177, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_36 :
    m9t03_04bbaba_odBoxOk 3
      ⟨2354, 2355, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_37 :
    m9t03_04bbaba_odBoxOk 3
      ⟨2355, 2356, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_38 :
    m9t03_04bbaba_odBoxOk 3
      ⟨2356, 2357, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_39 :
    m9t03_04bbaba_odBoxOk 3
      ⟨2357, 2358, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_40 :
    m9t03_04bbaba_odBoxOk 3
      ⟨2358, 2359, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_41 :
    m9t03_04bbaba_odBoxOk 3
      ⟨2359, 2360, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_42 :
    m9t03_04bbaba_odBoxOk 3
      ⟨2360, 2361, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_43 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4722, 4723, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_44 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4723, 4724, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_45 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4724, 4725, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_46 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4725, 4726, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_47 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4726, 4727, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_48 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4727, 4728, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_49 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4728, 4729, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_50 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4729, 4730, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_51 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4730, 4731, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_52 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4731, 4733, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_53 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4733, 4735, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_54 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4735, 4737, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_55 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4737, 4739, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_56 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4739, 4741, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_57 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4741, 4743, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_58 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4743, 4747, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_59 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4747, 4751, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_60 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4751, 4755, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_61 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4755, 4759, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_62 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4759, 4763, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_63 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4763, 4767, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_64 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4767, 4771, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_65 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4771, 4775, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_66 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4775, 4783, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_67 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4783, 4791, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_68 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4791, 4799, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_69 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4799, 4807, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_70 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4807, 4815, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_71 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4815, 4823, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_72 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4823, 4831, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_73 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4831, 4839, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_74 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4839, 4847, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_75 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4847, 4855, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_76 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4855, 4871, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_77 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4871, 4887, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_78 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4887, 4903, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_79 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4903, 4919, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_80 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4919, 4935, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_81 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4935, 4951, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_82 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4951, 4967, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_83 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4967, 4983, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_84 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4983, 4999, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_85 :
    m9t03_04bbaba_odBoxOk 3
      ⟨4999, 5015, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_86 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5015, 5031, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_87 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5031, 5047, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_88 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5047, 5063, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_89 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5063, 5079, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_90 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5079, 5095, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_91 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5095, 5111, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_92 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5111, 5127, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_93 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5127, 5143, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_94 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5143, 5175, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_95 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5175, 5207, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_96 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5207, 5239, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_97 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5239, 5271, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_98 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5271, 5303, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_99 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5303, 5335, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_100 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5335, 5367, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_101 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5367, 5399, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_102 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5399, 5431, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_103 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5431, 5463, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_104 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5463, 5495, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_105 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5495, 5527, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_106 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5527, 5543, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_107 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5543, 5559, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_108 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5559, 5575, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_109 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5575, 5591, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_110 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5591, 5607, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_111 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5607, 5623, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_112 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5623, 5639, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_113 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5639, 5655, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_114 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5655, 5671, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_115 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5671, 5687, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_116 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5687, 5703, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_117 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5703, 5719, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_118 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5719, 5735, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_119 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5735, 5751, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_120 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5751, 5767, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_121 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5767, 5783, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_122 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5783, 5799, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_123 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5799, 5815, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_124 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5815, 5831, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_125 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5831, 5847, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_126 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5847, 5863, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_127 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5863, 5879, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_128 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5879, 5895, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_129 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5895, 5911, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_130 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5911, 5927, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_131 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5927, 5943, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_132 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5943, 5959, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_133 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5959, 5975, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_134 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5975, 5991, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_135 :
    m9t03_04bbaba_odBoxOk 3
      ⟨5991, 6007, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_136 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6007, 6023, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_137 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6023, 6039, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_138 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6039, 6055, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_139 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6055, 6071, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_140 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6071, 6103, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_141 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6103, 6135, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_142 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6135, 6167, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_143 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6167, 6199, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_144 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6199, 6231, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_145 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6231, 6263, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_146 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6263, 6295, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_147 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6295, 6327, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_148 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6327, 6359, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_149 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6359, 6391, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_150 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6391, 6423, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_151 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6423, 6455, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_152 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6455, 6519, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_153 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6519, 6583, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_154 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6583, 6647, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_155 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6647, 6711, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_156 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6711, 6775, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_157 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6775, 6839, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_158 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6839, 6903, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_159 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6903, 6967, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_160 :
    m9t03_04bbaba_odBoxOk 3
      ⟨6967, 7031, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_161 :
    m9t03_04bbaba_odBoxOk 3
      ⟨7031, 7095, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_162 :
    m9t03_04bbaba_odBoxOk 3
      ⟨7095, 7159, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_163 :
    m9t03_04bbaba_odBoxOk 3
      ⟨7159, 7223, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_164 :
    m9t03_04bbaba_odBoxOk 3
      ⟨7223, 7351, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_165 :
    m9t03_04bbaba_odBoxOk 3
      ⟨7351, 7479, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_166 :
    m9t03_04bbaba_odBoxOk 3
      ⟨7479, 7607, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_167 :
    m9t03_04bbaba_odBoxOk 3
      ⟨7607, 7735, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_168 :
    m9t03_04bbaba_odBoxOk 3
      ⟨7735, 7863, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_169 :
    m9t03_04bbaba_odBoxOk 3
      ⟨7863, 7991, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_170 :
    m9t03_04bbaba_odBoxOk 3
      ⟨7991, 8119, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_171 :
    m9t03_04bbaba_odBoxOk 3
      ⟨8119, 8247, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_172 :
    m9t03_04bbaba_odBoxOk 3
      ⟨8247, 8375, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_173 :
    m9t03_04bbaba_odBoxOk 3
      ⟨8375, 8503, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_174 :
    m9t03_04bbaba_odBoxOk 3
      ⟨8503, 8631, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_175 :
    m9t03_04bbaba_odBoxOk 3
      ⟨8631, 8759, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_176 :
    m9t03_04bbaba_odBoxOk 3
      ⟨8759, 8887, 1024, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_177 :
    m9t03_04bbaba_odBoxOk 3
      ⟨8887, 9015, 1024, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_178 :
    m9t03_04bbaba_odBoxOk 3
      ⟨9015, 9143, 1024, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_179 :
    m9t03_04bbaba_odBoxOk 3
      ⟨9143, 9271, 1024, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_180 :
    m9t03_04bbaba_odBoxOk 3
      ⟨9271, 9527, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_181 :
    m9t03_04bbaba_odBoxOk 3
      ⟨9527, 9783, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_182 :
    m9t03_04bbaba_odBoxOk 3
      ⟨9783, 10039, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_183 :
    m9t03_04bbaba_odBoxOk 3
      ⟨10039, 10295, 1024, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_184 :
    m9t03_04bbaba_odBoxOk 3
      ⟨10295, 10551, 1024, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_185 :
    m9t03_04bbaba_odBoxOk 3
      ⟨10551, 10807, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_186 :
    m9t03_04bbaba_odBoxOk 3
      ⟨10807, 11063, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_187 :
    m9t03_04bbaba_odBoxOk 3
      ⟨11063, 11319, 1024, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_188 :
    m9t03_04bbaba_odBoxOk 3
      ⟨11319, 11575, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_189 :
    m9t03_04bbaba_odBoxOk 3
      ⟨11575, 11831, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_190 :
    m9t03_04bbaba_odBoxOk 3
      ⟨11831, 12087, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_191 :
    m9t03_04bbaba_odBoxOk 3
      ⟨12087, 12343, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_192 :
    m9t03_04bbaba_odBoxOk 3
      ⟨12343, 12599, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_193 :
    m9t03_04bbaba_odBoxOk 3
      ⟨12599, 12855, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_194 :
    m9t03_04bbaba_odBoxOk 3
      ⟨12855, 13111, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_195 :
    m9t03_04bbaba_odBoxOk 3
      ⟨13111, 13367, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_196 :
    m9t03_04bbaba_odBoxOk 3
      ⟨13367, 13623, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_197 :
    m9t03_04bbaba_odBoxOk 3
      ⟨13623, 13879, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_198 :
    m9t03_04bbaba_odBoxOk 3
      ⟨13879, 14135, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_199 :
    m9t03_04bbaba_odBoxOk 3
      ⟨14135, 14647, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_200 :
    m9t03_04bbaba_odBoxOk 3
      ⟨14647, 15159, 1024, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_201 :
    m9t03_04bbaba_odBoxOk 3
      ⟨15159, 15671, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_202 :
    m9t03_04bbaba_odBoxOk 3
      ⟨15671, 16183, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_203 :
    m9t03_04bbaba_odBoxOk 3
      ⟨16183, 16695, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_204 :
    m9t03_04bbaba_odBoxOk 3
      ⟨16695, 17207, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_205 :
    m9t03_04bbaba_odBoxOk 3
      ⟨17207, 17719, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_206 :
    m9t03_04bbaba_odBoxOk 3
      ⟨17719, 18231, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_207 :
    m9t03_04bbaba_odBoxOk 3
      ⟨18231, 18743, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_208 :
    m9t03_04bbaba_odBoxOk 3
      ⟨18743, 19255, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_209 :
    m9t03_04bbaba_odBoxOk 3
      ⟨19255, 19767, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_210 :
    m9t03_04bbaba_odBoxOk 3
      ⟨19767, 20279, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_211 :
    m9t03_04bbaba_odBoxOk 3
      ⟨20279, 20791, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_212 :
    m9t03_04bbaba_odBoxOk 3
      ⟨20791, 21303, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_213 :
    m9t03_04bbaba_odBoxOk 3
      ⟨21303, 22327, 1024, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_214 :
    m9t03_04bbaba_odBoxOk 3
      ⟨22327, 23351, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_215 :
    m9t03_04bbaba_odBoxOk 3
      ⟨23351, 24375, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_216 :
    m9t03_04bbaba_odBoxOk 3
      ⟨24375, 25399, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_217 :
    m9t03_04bbaba_odBoxOk 3
      ⟨25399, 26423, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_218 :
    m9t03_04bbaba_odBoxOk 3
      ⟨26423, 27447, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_219 :
    m9t03_04bbaba_odBoxOk 3
      ⟨27447, 28471, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_220 :
    m9t03_04bbaba_odBoxOk 3
      ⟨28471, 29495, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_221 :
    m9t03_04bbaba_odBoxOk 3
      ⟨29495, 30519, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_222 :
    m9t03_04bbaba_odBoxOk 3
      ⟨30519, 31543, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_223 :
    m9t03_04bbaba_odBoxOk 3
      ⟨31543, 32567, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_224 :
    m9t03_04bbaba_odBoxOk 3
      ⟨32567, 33591, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_225 :
    m9t03_04bbaba_odBoxOk 3
      ⟨33591, 35639, 1024, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_226 :
    m9t03_04bbaba_odBoxOk 3
      ⟨35639, 37687, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_227 :
    m9t03_04bbaba_odBoxOk 3
      ⟨37687, 39735, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_228 :
    m9t03_04bbaba_odBoxOk 3
      ⟨39735, 41783, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_229 :
    m9t03_04bbaba_odBoxOk 3
      ⟨41783, 43831, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_230 :
    m9t03_04bbaba_odBoxOk 3
      ⟨43831, 45879, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_231 :
    m9t03_04bbaba_odBoxOk 3
      ⟨91758, 95031, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_232 :
    m9t03_04bbaba_odBoxOk 3
      ⟨95031, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaba_pPos m9t03_04bbaba_pNeg m9t03_04bbaba_pPosCol m9t03_04bbaba_pNegCol
      4135 4136 11104 11105 8000 3
      48 1
      4751 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaba_pPos m9t03_04bbaba_pNeg m9t03_04bbaba_pPosCol m9t03_04bbaba_pNegCol
      4135 4136 11104 11105 8000 3
      48 1
      4 1 (m9t03_04bbaba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_59 <|
  hr
private theorem m9t03_04bbaba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaba_pPos m9t03_04bbaba_pNeg m9t03_04bbaba_pPosCol m9t03_04bbaba_pNegCol
      4135 4136 11104 11105 8000 3
      48 1
      5751 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaba_pPos m9t03_04bbaba_pNeg m9t03_04bbaba_pPosCol m9t03_04bbaba_pNegCol
      4135 4136 11104 11105 8000 3
      48 1
      4751 1024 (m9t03_04bbaba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_119 <|
  hr
private theorem m9t03_04bbaba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaba_pPos m9t03_04bbaba_pNeg m9t03_04bbaba_pPosCol m9t03_04bbaba_pNegCol
      4135 4136 11104 11105 8000 3
      48 1
      9271 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaba_pPos m9t03_04bbaba_pNeg m9t03_04bbaba_pPosCol m9t03_04bbaba_pNegCol
      4135 4136 11104 11105 8000 3
      48 1
      5751 1024 (m9t03_04bbaba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_179 <|
  hr
private theorem m9t03_04bbaba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaba_pPos m9t03_04bbaba_pNeg m9t03_04bbaba_pPosCol m9t03_04bbaba_pNegCol
      4135 4136 11104 11105 8000 3
      48 1
      9271 1024 m9t03_04bbaba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaba_od3_232 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t03_04bbaba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaba_pPos m9t03_04bbaba_pNeg m9t03_04bbaba_pPosCol m9t03_04bbaba_pNegCol
      4135 4136 11104 11105 8000 3
      48 1
      4 1 m9t03_04bbaba_od3_boxes = true :=
  m9t03_04bbaba_od3_ok_s0 <|
  m9t03_04bbaba_od3_ok_s1 <|
  m9t03_04bbaba_od3_ok_s2 <|
  m9t03_04bbaba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
