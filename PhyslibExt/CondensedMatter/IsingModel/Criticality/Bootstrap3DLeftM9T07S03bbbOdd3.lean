/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03bbbCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.397875,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t07s_03bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03bbb_od3_0 :
    m9t07s_03bbb_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_1 :
    m9t07s_03bbb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_2 :
    m9t07s_03bbb_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_3 :
    m9t07s_03bbb_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_4 :
    m9t07s_03bbb_odBoxOk 3
      ⟨67, 68, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_5 :
    m9t07s_03bbb_odBoxOk 3
      ⟨68, 69, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_6 :
    m9t07s_03bbb_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_7 :
    m9t07s_03bbb_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_8 :
    m9t07s_03bbb_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_9 :
    m9t07s_03bbb_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_10 :
    m9t07s_03bbb_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_11 :
    m9t07s_03bbb_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_12 :
    m9t07s_03bbb_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_13 :
    m9t07s_03bbb_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_14 :
    m9t07s_03bbb_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_15 :
    m9t07s_03bbb_odBoxOk 3
      ⟨582, 583, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_16 :
    m9t07s_03bbb_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_17 :
    m9t07s_03bbb_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_18 :
    m9t07s_03bbb_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_19 :
    m9t07s_03bbb_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_20 :
    m9t07s_03bbb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_21 :
    m9t07s_03bbb_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_22 :
    m9t07s_03bbb_odBoxOk 3
      ⟨589, 590, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_23 :
    m9t07s_03bbb_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_24 :
    m9t07s_03bbb_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_25 :
    m9t07s_03bbb_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_26 :
    m9t07s_03bbb_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_27 :
    m9t07s_03bbb_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_28 :
    m9t07s_03bbb_odBoxOk 3
      ⟨2370, 2371, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_29 :
    m9t07s_03bbb_odBoxOk 3
      ⟨2371, 2372, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_30 :
    m9t07s_03bbb_odBoxOk 3
      ⟨2372, 2373, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_31 :
    m9t07s_03bbb_odBoxOk 3
      ⟨2373, 2374, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_32 :
    m9t07s_03bbb_odBoxOk 3
      ⟨2374, 2375, 512, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_33 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4750, 4751, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_34 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4751, 4752, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_35 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4752, 4753, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_36 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4753, 4755, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_37 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4755, 4757, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_38 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4757, 4759, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_39 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4759, 4761, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_40 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4761, 4765, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_41 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4765, 4769, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_42 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4769, 4773, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_43 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4773, 4777, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_44 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4777, 4785, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_45 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4785, 4793, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_46 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4793, 4801, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_47 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4801, 4809, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_48 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4809, 4817, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_49 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4817, 4833, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_50 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4833, 4849, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_51 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4849, 4865, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_52 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4865, 4881, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_53 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4881, 4897, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_54 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4897, 4913, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_55 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4913, 4945, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_56 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4945, 4977, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_57 :
    m9t07s_03bbb_odBoxOk 3
      ⟨4977, 5009, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_58 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5009, 5041, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_59 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5041, 5073, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_60 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5073, 5105, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_61 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5105, 5137, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_62 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5137, 5201, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_63 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5201, 5265, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_64 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5265, 5329, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_65 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5329, 5393, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_66 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5393, 5457, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_67 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5457, 5521, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_68 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5521, 5585, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_69 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5585, 5649, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_70 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5649, 5713, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_71 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5713, 5841, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_72 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5841, 5969, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_73 :
    m9t07s_03bbb_odBoxOk 3
      ⟨5969, 6097, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_74 :
    m9t07s_03bbb_odBoxOk 3
      ⟨6097, 6225, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_75 :
    m9t07s_03bbb_odBoxOk 3
      ⟨6225, 6353, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_76 :
    m9t07s_03bbb_odBoxOk 3
      ⟨6353, 6481, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_77 :
    m9t07s_03bbb_odBoxOk 3
      ⟨6481, 6609, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_78 :
    m9t07s_03bbb_odBoxOk 3
      ⟨6609, 6737, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_79 :
    m9t07s_03bbb_odBoxOk 3
      ⟨6737, 6865, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_80 :
    m9t07s_03bbb_odBoxOk 3
      ⟨6865, 6993, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_81 :
    m9t07s_03bbb_odBoxOk 3
      ⟨6993, 7121, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_82 :
    m9t07s_03bbb_odBoxOk 3
      ⟨7121, 7249, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_83 :
    m9t07s_03bbb_odBoxOk 3
      ⟨7249, 7377, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_84 :
    m9t07s_03bbb_odBoxOk 3
      ⟨7377, 7505, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_85 :
    m9t07s_03bbb_odBoxOk 3
      ⟨7505, 7633, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_86 :
    m9t07s_03bbb_odBoxOk 3
      ⟨7633, 7761, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_87 :
    m9t07s_03bbb_odBoxOk 3
      ⟨7761, 7889, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_88 :
    m9t07s_03bbb_odBoxOk 3
      ⟨7889, 8017, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_89 :
    m9t07s_03bbb_odBoxOk 3
      ⟨8017, 8145, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_90 :
    m9t07s_03bbb_odBoxOk 3
      ⟨8145, 8273, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_91 :
    m9t07s_03bbb_odBoxOk 3
      ⟨8273, 8401, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_92 :
    m9t07s_03bbb_odBoxOk 3
      ⟨8401, 8529, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_93 :
    m9t07s_03bbb_odBoxOk 3
      ⟨8529, 8657, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_94 :
    m9t07s_03bbb_odBoxOk 3
      ⟨8657, 8721, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_95 :
    m9t07s_03bbb_odBoxOk 3
      ⟨8721, 8785, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_96 :
    m9t07s_03bbb_odBoxOk 3
      ⟨8785, 8849, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_97 :
    m9t07s_03bbb_odBoxOk 3
      ⟨8849, 8913, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_98 :
    m9t07s_03bbb_odBoxOk 3
      ⟨8913, 8977, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_99 :
    m9t07s_03bbb_odBoxOk 3
      ⟨8977, 9041, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_100 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9041, 9105, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_101 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9105, 9169, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_102 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9169, 9233, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_103 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9233, 9297, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_104 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9297, 9361, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_105 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9361, 9425, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_106 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9425, 9489, 1024, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_107 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9489, 9521, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_108 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9521, 9553, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_109 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9553, 9585, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_110 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9585, 9617, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_111 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9617, 9649, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_112 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9649, 9681, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_113 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9681, 9713, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_114 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9713, 9745, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_115 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9745, 9809, 1024, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_116 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9809, 9873, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_117 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9873, 9937, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_118 :
    m9t07s_03bbb_odBoxOk 3
      ⟨9937, 10001, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_119 :
    m9t07s_03bbb_odBoxOk 3
      ⟨10001, 10065, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_120 :
    m9t07s_03bbb_odBoxOk 3
      ⟨10065, 10129, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_121 :
    m9t07s_03bbb_odBoxOk 3
      ⟨10129, 10193, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_122 :
    m9t07s_03bbb_odBoxOk 3
      ⟨10193, 10257, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_123 :
    m9t07s_03bbb_odBoxOk 3
      ⟨10257, 10321, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_124 :
    m9t07s_03bbb_odBoxOk 3
      ⟨10321, 10385, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_125 :
    m9t07s_03bbb_odBoxOk 3
      ⟨10385, 10513, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_126 :
    m9t07s_03bbb_odBoxOk 3
      ⟨10513, 10641, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_127 :
    m9t07s_03bbb_odBoxOk 3
      ⟨10641, 10769, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_128 :
    m9t07s_03bbb_odBoxOk 3
      ⟨10769, 10897, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_129 :
    m9t07s_03bbb_odBoxOk 3
      ⟨10897, 11025, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_130 :
    m9t07s_03bbb_odBoxOk 3
      ⟨11025, 11153, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_131 :
    m9t07s_03bbb_odBoxOk 3
      ⟨11153, 11281, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_132 :
    m9t07s_03bbb_odBoxOk 3
      ⟨11281, 11409, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_133 :
    m9t07s_03bbb_odBoxOk 3
      ⟨11409, 11537, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_134 :
    m9t07s_03bbb_odBoxOk 3
      ⟨11537, 11665, 1024, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_135 :
    m9t07s_03bbb_odBoxOk 3
      ⟨11665, 11921, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_136 :
    m9t07s_03bbb_odBoxOk 3
      ⟨11921, 12177, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_137 :
    m9t07s_03bbb_odBoxOk 3
      ⟨12177, 12433, 1024, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_138 :
    m9t07s_03bbb_odBoxOk 3
      ⟨12433, 12689, 1024, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_139 :
    m9t07s_03bbb_odBoxOk 3
      ⟨12689, 12945, 1024, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_140 :
    m9t07s_03bbb_odBoxOk 3
      ⟨12945, 13201, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_141 :
    m9t07s_03bbb_odBoxOk 3
      ⟨13201, 13457, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_142 :
    m9t07s_03bbb_odBoxOk 3
      ⟨13457, 13713, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_143 :
    m9t07s_03bbb_odBoxOk 3
      ⟨13713, 13969, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_144 :
    m9t07s_03bbb_odBoxOk 3
      ⟨13969, 14225, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_145 :
    m9t07s_03bbb_odBoxOk 3
      ⟨14225, 14481, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_146 :
    m9t07s_03bbb_odBoxOk 3
      ⟨14481, 14993, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_147 :
    m9t07s_03bbb_odBoxOk 3
      ⟨14993, 15505, 1024, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_148 :
    m9t07s_03bbb_odBoxOk 3
      ⟨15505, 16017, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_149 :
    m9t07s_03bbb_odBoxOk 3
      ⟨16017, 16529, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_150 :
    m9t07s_03bbb_odBoxOk 3
      ⟨16529, 17041, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_151 :
    m9t07s_03bbb_odBoxOk 3
      ⟨17041, 17553, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_152 :
    m9t07s_03bbb_odBoxOk 3
      ⟨17553, 18065, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_153 :
    m9t07s_03bbb_odBoxOk 3
      ⟨18065, 18577, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_154 :
    m9t07s_03bbb_odBoxOk 3
      ⟨18577, 19089, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_155 :
    m9t07s_03bbb_odBoxOk 3
      ⟨19089, 19601, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_156 :
    m9t07s_03bbb_odBoxOk 3
      ⟨19601, 20113, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_157 :
    m9t07s_03bbb_odBoxOk 3
      ⟨20113, 20625, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_158 :
    m9t07s_03bbb_odBoxOk 3
      ⟨20625, 21649, 1024, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_159 :
    m9t07s_03bbb_odBoxOk 3
      ⟨21649, 22673, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_160 :
    m9t07s_03bbb_odBoxOk 3
      ⟨22673, 23697, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_161 :
    m9t07s_03bbb_odBoxOk 3
      ⟨23697, 24721, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_162 :
    m9t07s_03bbb_odBoxOk 3
      ⟨24721, 25745, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_163 :
    m9t07s_03bbb_odBoxOk 3
      ⟨25745, 26769, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_164 :
    m9t07s_03bbb_odBoxOk 3
      ⟨26769, 27793, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_165 :
    m9t07s_03bbb_odBoxOk 3
      ⟨27793, 28817, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_166 :
    m9t07s_03bbb_odBoxOk 3
      ⟨28817, 29841, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_167 :
    m9t07s_03bbb_odBoxOk 3
      ⟨29841, 30865, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_168 :
    m9t07s_03bbb_odBoxOk 3
      ⟨30865, 31889, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_169 :
    m9t07s_03bbb_odBoxOk 3
      ⟨31889, 32913, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_170 :
    m9t07s_03bbb_odBoxOk 3
      ⟨32913, 34961, 1024, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_171 :
    m9t07s_03bbb_odBoxOk 3
      ⟨34961, 37009, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_172 :
    m9t07s_03bbb_odBoxOk 3
      ⟨37009, 39057, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_173 :
    m9t07s_03bbb_odBoxOk 3
      ⟨39057, 41105, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_174 :
    m9t07s_03bbb_odBoxOk 3
      ⟨41105, 43153, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_175 :
    m9t07s_03bbb_odBoxOk 3
      ⟨43153, 45201, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_176 :
    m9t07s_03bbb_odBoxOk 3
      ⟨90402, 94353, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_177 :
    m9t07s_03bbb_odBoxOk 3
      ⟨94353, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 3
      48 1
      5073 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 3
      48 1
      4 1 (m9t07s_03bbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_59 <|
  hr
private theorem m9t07s_03bbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 3
      48 1
      10065 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 3
      48 1
      5073 1024 (m9t07s_03bbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_119 <|
  hr
private theorem m9t07s_03bbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 3
      48 1
      10065 1024 m9t07s_03bbb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od3_177 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07s_03bbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 3
      48 1
      4 1 m9t07s_03bbb_od3_boxes = true :=
  m9t07s_03bbb_od3_ok_s0 <|
  m9t07s_03bbb_od3_ok_s1 <|
  m9t07s_03bbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
