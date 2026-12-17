/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbabCore

/-!
# Mixed Odd Chunk 3 for `[0.518312,0.5184]x[1.3935,1.39375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6p1d_00bbab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1d_00bbab_od3_0 :
    b6p1d_00bbab_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_1 :
    b6p1d_00bbab_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_2 :
    b6p1d_00bbab_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_3 :
    b6p1d_00bbab_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_4 :
    b6p1d_00bbab_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_5 :
    b6p1d_00bbab_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_6 :
    b6p1d_00bbab_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_7 :
    b6p1d_00bbab_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_8 :
    b6p1d_00bbab_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_9 :
    b6p1d_00bbab_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_10 :
    b6p1d_00bbab_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_11 :
    b6p1d_00bbab_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_12 :
    b6p1d_00bbab_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_13 :
    b6p1d_00bbab_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_14 :
    b6p1d_00bbab_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_15 :
    b6p1d_00bbab_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_16 :
    b6p1d_00bbab_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_17 :
    b6p1d_00bbab_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_18 :
    b6p1d_00bbab_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_19 :
    b6p1d_00bbab_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_20 :
    b6p1d_00bbab_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_21 :
    b6p1d_00bbab_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_22 :
    b6p1d_00bbab_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_23 :
    b6p1d_00bbab_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_24 :
    b6p1d_00bbab_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_25 :
    b6p1d_00bbab_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_26 :
    b6p1d_00bbab_odBoxOk 3
      ⟨583, 584, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_27 :
    b6p1d_00bbab_odBoxOk 3
      ⟨1168, 1169, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_28 :
    b6p1d_00bbab_odBoxOk 3
      ⟨1169, 1170, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_29 :
    b6p1d_00bbab_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_30 :
    b6p1d_00bbab_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_31 :
    b6p1d_00bbab_odBoxOk 3
      ⟨1172, 1173, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_32 :
    b6p1d_00bbab_odBoxOk 3
      ⟨1173, 1174, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_33 :
    b6p1d_00bbab_odBoxOk 3
      ⟨1174, 1175, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_34 :
    b6p1d_00bbab_odBoxOk 3
      ⟨1175, 1176, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_35 :
    b6p1d_00bbab_odBoxOk 3
      ⟨1176, 1177, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_36 :
    b6p1d_00bbab_odBoxOk 3
      ⟨2354, 2355, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_37 :
    b6p1d_00bbab_odBoxOk 3
      ⟨2355, 2356, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_38 :
    b6p1d_00bbab_odBoxOk 3
      ⟨2356, 2357, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_39 :
    b6p1d_00bbab_odBoxOk 3
      ⟨2357, 2358, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_40 :
    b6p1d_00bbab_odBoxOk 3
      ⟨2358, 2359, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_41 :
    b6p1d_00bbab_odBoxOk 3
      ⟨2359, 2360, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_42 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4720, 4721, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_43 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4721, 4722, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_44 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4722, 4723, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_45 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4723, 4724, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_46 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4724, 4725, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_47 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4725, 4726, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_48 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4726, 4727, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_49 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4727, 4728, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_50 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4728, 4729, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_51 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4729, 4730, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_52 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4730, 4731, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_53 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4731, 4733, 1024, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_54 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4733, 4735, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_55 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4735, 4737, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_56 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4737, 4739, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_57 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4739, 4741, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_58 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4741, 4743, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_59 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4743, 4747, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_60 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4747, 4751, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_61 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4751, 4755, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_62 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4755, 4759, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_63 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4759, 4763, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_64 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4763, 4767, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_65 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4767, 4771, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_66 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4771, 4779, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_67 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4779, 4787, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_68 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4787, 4795, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_69 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4795, 4803, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_70 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4803, 4811, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_71 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4811, 4819, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_72 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4819, 4827, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_73 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4827, 4835, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_74 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4835, 4843, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_75 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4843, 4851, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_76 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4851, 4867, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_77 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4867, 4883, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_78 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4883, 4899, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_79 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4899, 4915, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_80 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4915, 4931, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_81 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4931, 4947, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_82 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4947, 4963, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_83 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4963, 4979, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_84 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4979, 4995, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_85 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4995, 5011, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_86 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5011, 5027, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_87 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5027, 5043, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_88 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5043, 5059, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_89 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5059, 5075, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_90 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5075, 5091, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_91 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5091, 5123, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_92 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5123, 5155, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_93 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5155, 5187, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_94 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5187, 5219, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_95 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5219, 5251, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_96 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5251, 5283, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_97 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5283, 5315, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_98 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5315, 5347, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_99 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5347, 5379, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_100 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5379, 5411, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_101 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5411, 5443, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_102 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5443, 5475, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_103 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5475, 5507, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_104 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5507, 5539, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_105 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5539, 5571, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_106 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5571, 5603, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_107 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5603, 5635, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_108 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5635, 5667, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_109 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5667, 5699, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_110 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5699, 5731, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_111 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5731, 5747, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_112 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5747, 5763, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_113 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5763, 5779, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_114 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5779, 5795, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_115 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5795, 5811, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_116 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5811, 5827, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_117 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5827, 5843, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_118 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5843, 5859, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_119 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5859, 5875, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_120 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5875, 5891, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_121 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5891, 5907, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_122 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5907, 5923, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_123 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5923, 5939, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_124 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5939, 5955, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_125 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5955, 5971, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_126 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5971, 5987, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_127 :
    b6p1d_00bbab_odBoxOk 3
      ⟨5987, 6003, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_128 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6003, 6019, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_129 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6019, 6035, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_130 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6035, 6051, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_131 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6051, 6067, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_132 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6067, 6083, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_133 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6083, 6099, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_134 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6099, 6115, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_135 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6115, 6131, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_136 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6131, 6147, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_137 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6147, 6163, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_138 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6163, 6179, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_139 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6179, 6211, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_140 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6211, 6243, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_141 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6243, 6275, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_142 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6275, 6307, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_143 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6307, 6339, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_144 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6339, 6371, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_145 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6371, 6403, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_146 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6403, 6435, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_147 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6435, 6467, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_148 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6467, 6499, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_149 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6499, 6531, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_150 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6531, 6563, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_151 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6563, 6627, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_152 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6627, 6691, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_153 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6691, 6755, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_154 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6755, 6819, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_155 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6819, 6883, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_156 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6883, 6947, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_157 :
    b6p1d_00bbab_odBoxOk 3
      ⟨6947, 7011, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_158 :
    b6p1d_00bbab_odBoxOk 3
      ⟨7011, 7075, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_159 :
    b6p1d_00bbab_odBoxOk 3
      ⟨7075, 7139, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_160 :
    b6p1d_00bbab_odBoxOk 3
      ⟨7139, 7203, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_161 :
    b6p1d_00bbab_odBoxOk 3
      ⟨7203, 7267, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_162 :
    b6p1d_00bbab_odBoxOk 3
      ⟨7267, 7331, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_163 :
    b6p1d_00bbab_odBoxOk 3
      ⟨7331, 7395, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_164 :
    b6p1d_00bbab_odBoxOk 3
      ⟨7395, 7523, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_165 :
    b6p1d_00bbab_odBoxOk 3
      ⟨7523, 7651, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_166 :
    b6p1d_00bbab_odBoxOk 3
      ⟨7651, 7779, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_167 :
    b6p1d_00bbab_odBoxOk 3
      ⟨7779, 7907, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_168 :
    b6p1d_00bbab_odBoxOk 3
      ⟨7907, 8035, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_169 :
    b6p1d_00bbab_odBoxOk 3
      ⟨8035, 8163, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_170 :
    b6p1d_00bbab_odBoxOk 3
      ⟨8163, 8291, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_171 :
    b6p1d_00bbab_odBoxOk 3
      ⟨8291, 8419, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_172 :
    b6p1d_00bbab_odBoxOk 3
      ⟨8419, 8547, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_173 :
    b6p1d_00bbab_odBoxOk 3
      ⟨8547, 8675, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_174 :
    b6p1d_00bbab_odBoxOk 3
      ⟨8675, 8803, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_175 :
    b6p1d_00bbab_odBoxOk 3
      ⟨8803, 8931, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_176 :
    b6p1d_00bbab_odBoxOk 3
      ⟨8931, 9059, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_177 :
    b6p1d_00bbab_odBoxOk 3
      ⟨9059, 9187, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_178 :
    b6p1d_00bbab_odBoxOk 3
      ⟨9187, 9315, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_179 :
    b6p1d_00bbab_odBoxOk 3
      ⟨9315, 9443, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_180 :
    b6p1d_00bbab_odBoxOk 3
      ⟨9443, 9699, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_181 :
    b6p1d_00bbab_odBoxOk 3
      ⟨9699, 9955, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_182 :
    b6p1d_00bbab_odBoxOk 3
      ⟨9955, 10211, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_183 :
    b6p1d_00bbab_odBoxOk 3
      ⟨10211, 10467, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_184 :
    b6p1d_00bbab_odBoxOk 3
      ⟨10467, 10723, 1024, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_185 :
    b6p1d_00bbab_odBoxOk 3
      ⟨10723, 10979, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_186 :
    b6p1d_00bbab_odBoxOk 3
      ⟨10979, 11235, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_187 :
    b6p1d_00bbab_odBoxOk 3
      ⟨11235, 11491, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_188 :
    b6p1d_00bbab_odBoxOk 3
      ⟨11491, 11747, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_189 :
    b6p1d_00bbab_odBoxOk 3
      ⟨11747, 12003, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_190 :
    b6p1d_00bbab_odBoxOk 3
      ⟨12003, 12259, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_191 :
    b6p1d_00bbab_odBoxOk 3
      ⟨12259, 12515, 1024, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_192 :
    b6p1d_00bbab_odBoxOk 3
      ⟨12515, 12771, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_193 :
    b6p1d_00bbab_odBoxOk 3
      ⟨12771, 13027, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_194 :
    b6p1d_00bbab_odBoxOk 3
      ⟨13027, 13283, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_195 :
    b6p1d_00bbab_odBoxOk 3
      ⟨13283, 13539, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_196 :
    b6p1d_00bbab_odBoxOk 3
      ⟨13539, 14051, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_197 :
    b6p1d_00bbab_odBoxOk 3
      ⟨14051, 14563, 1024, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_198 :
    b6p1d_00bbab_odBoxOk 3
      ⟨14563, 15075, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_199 :
    b6p1d_00bbab_odBoxOk 3
      ⟨15075, 15587, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_200 :
    b6p1d_00bbab_odBoxOk 3
      ⟨15587, 16099, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_201 :
    b6p1d_00bbab_odBoxOk 3
      ⟨16099, 16611, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_202 :
    b6p1d_00bbab_odBoxOk 3
      ⟨16611, 17123, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_203 :
    b6p1d_00bbab_odBoxOk 3
      ⟨17123, 17635, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_204 :
    b6p1d_00bbab_odBoxOk 3
      ⟨17635, 18147, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_205 :
    b6p1d_00bbab_odBoxOk 3
      ⟨18147, 18659, 1024, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_206 :
    b6p1d_00bbab_odBoxOk 3
      ⟨18659, 19171, 1024, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_207 :
    b6p1d_00bbab_odBoxOk 3
      ⟨19171, 19683, 1024, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_208 :
    b6p1d_00bbab_odBoxOk 3
      ⟨19683, 20707, 1024, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_209 :
    b6p1d_00bbab_odBoxOk 3
      ⟨20707, 21731, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_210 :
    b6p1d_00bbab_odBoxOk 3
      ⟨21731, 22755, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_211 :
    b6p1d_00bbab_odBoxOk 3
      ⟨22755, 23779, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_212 :
    b6p1d_00bbab_odBoxOk 3
      ⟨23779, 24803, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_213 :
    b6p1d_00bbab_odBoxOk 3
      ⟨24803, 25827, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_214 :
    b6p1d_00bbab_odBoxOk 3
      ⟨25827, 26851, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_215 :
    b6p1d_00bbab_odBoxOk 3
      ⟨26851, 27875, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_216 :
    b6p1d_00bbab_odBoxOk 3
      ⟨27875, 28899, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_217 :
    b6p1d_00bbab_odBoxOk 3
      ⟨28899, 29923, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_218 :
    b6p1d_00bbab_odBoxOk 3
      ⟨29923, 31971, 1024, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_219 :
    b6p1d_00bbab_odBoxOk 3
      ⟨31971, 34019, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_220 :
    b6p1d_00bbab_odBoxOk 3
      ⟨34019, 36067, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_221 :
    b6p1d_00bbab_odBoxOk 3
      ⟨36067, 38115, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_222 :
    b6p1d_00bbab_odBoxOk 3
      ⟨38115, 40163, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_223 :
    b6p1d_00bbab_odBoxOk 3
      ⟨40163, 42211, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_224 :
    b6p1d_00bbab_odBoxOk 3
      ⟨42211, 44259, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_225 :
    b6p1d_00bbab_odBoxOk 3
      ⟨44259, 46307, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_226 :
    b6p1d_00bbab_odBoxOk 3
      ⟨46307, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 3
      48 1
      4747 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 3
      48 1
      4 1 (b6p1d_00bbab_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_59 <|
  hr
private theorem b6p1d_00bbab_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 3
      48 1
      5875 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 3
      48 1
      4747 1024 (b6p1d_00bbab_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_119 <|
  hr
private theorem b6p1d_00bbab_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 3
      48 1
      9443 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 3
      48 1
      5875 1024 (b6p1d_00bbab_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_179 <|
  hr
private theorem b6p1d_00bbab_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 3
      48 1
      9443 1024 b6p1d_00bbab_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od3_226 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6p1d_00bbab_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 3
      48 1
      4 1 b6p1d_00bbab_od3_boxes = true :=
  b6p1d_00bbab_od3_ok_s0 <|
  b6p1d_00bbab_od3_ok_s1 <|
  b6p1d_00bbab_od3_ok_s2 <|
  b6p1d_00bbab_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
