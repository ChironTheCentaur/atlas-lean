/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204bbabaCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.386,1.386125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t02_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_04bbaba_od3_0 :
    m9t02_04bbaba_odBoxOk 3
      ⟨512, 513, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_1 :
    m9t02_04bbaba_odBoxOk 3
      ⟨513, 515, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_2 :
    m9t02_04bbaba_odBoxOk 3
      ⟨515, 519, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_3 :
    m9t02_04bbaba_odBoxOk 3
      ⟨519, 523, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_4 :
    m9t02_04bbaba_odBoxOk 3
      ⟨523, 527, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_5 :
    m9t02_04bbaba_odBoxOk 3
      ⟨527, 531, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_6 :
    m9t02_04bbaba_odBoxOk 3
      ⟨531, 535, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_7 :
    m9t02_04bbaba_odBoxOk 3
      ⟨535, 539, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_8 :
    m9t02_04bbaba_odBoxOk 3
      ⟨539, 543, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_9 :
    m9t02_04bbaba_odBoxOk 3
      ⟨543, 547, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_10 :
    m9t02_04bbaba_odBoxOk 3
      ⟨547, 551, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_11 :
    m9t02_04bbaba_odBoxOk 3
      ⟨551, 555, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_12 :
    m9t02_04bbaba_odBoxOk 3
      ⟨555, 559, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_13 :
    m9t02_04bbaba_odBoxOk 3
      ⟨559, 563, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_14 :
    m9t02_04bbaba_odBoxOk 3
      ⟨563, 565, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_15 :
    m9t02_04bbaba_odBoxOk 3
      ⟨565, 567, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_16 :
    m9t02_04bbaba_odBoxOk 3
      ⟨567, 569, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_17 :
    m9t02_04bbaba_odBoxOk 3
      ⟨569, 571, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_18 :
    m9t02_04bbaba_odBoxOk 3
      ⟨571, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_19 :
    m9t02_04bbaba_odBoxOk 3
      ⟨573, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_20 :
    m9t02_04bbaba_odBoxOk 3
      ⟨575, 577, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_21 :
    m9t02_04bbaba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_22 :
    m9t02_04bbaba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_23 :
    m9t02_04bbaba_odBoxOk 3
      ⟨579, 580, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_24 :
    m9t02_04bbaba_odBoxOk 3
      ⟨580, 581, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_25 :
    m9t02_04bbaba_odBoxOk 3
      ⟨1162, 1163, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_26 :
    m9t02_04bbaba_odBoxOk 3
      ⟨1163, 1164, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_27 :
    m9t02_04bbaba_odBoxOk 3
      ⟨1164, 1165, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_28 :
    m9t02_04bbaba_odBoxOk 3
      ⟨1165, 1166, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_29 :
    m9t02_04bbaba_odBoxOk 3
      ⟨1166, 1167, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_30 :
    m9t02_04bbaba_odBoxOk 3
      ⟨1167, 1168, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_31 :
    m9t02_04bbaba_odBoxOk 3
      ⟨1168, 1169, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_32 :
    m9t02_04bbaba_odBoxOk 3
      ⟨1169, 1170, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_33 :
    m9t02_04bbaba_odBoxOk 3
      ⟨1170, 1171, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_34 :
    m9t02_04bbaba_odBoxOk 3
      ⟨1171, 1172, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_35 :
    m9t02_04bbaba_odBoxOk 3
      ⟨1172, 1173, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_36 :
    m9t02_04bbaba_odBoxOk 3
      ⟨1173, 1174, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_37 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2348, 2349, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_38 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2349, 2350, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_39 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2350, 2351, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_40 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2351, 2352, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_41 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2352, 2353, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_42 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2353, 2354, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_43 :
    m9t02_04bbaba_odBoxOk 3
      ⟨2354, 2355, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_44 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4710, 4711, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_45 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4711, 4712, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_46 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4712, 4713, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_47 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4713, 4714, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_48 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4714, 4715, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_49 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4715, 4716, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_50 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4716, 4717, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_51 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4717, 4718, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_52 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4718, 4719, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_53 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4719, 4720, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_54 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4720, 4721, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_55 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4721, 4723, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_56 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4723, 4725, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_57 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4725, 4727, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_58 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4727, 4729, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_59 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4729, 4731, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_60 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4731, 4733, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_61 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4733, 4735, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_62 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4735, 4739, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_63 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4739, 4743, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_64 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4743, 4747, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_65 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4747, 4751, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_66 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4751, 4755, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_67 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4755, 4759, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_68 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4759, 4763, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_69 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4763, 4767, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_70 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4767, 4771, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_71 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4771, 4779, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_72 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4779, 4787, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_73 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4787, 4795, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_74 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4795, 4803, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_75 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4803, 4811, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_76 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4811, 4819, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_77 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4819, 4827, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_78 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4827, 4835, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_79 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4835, 4843, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_80 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4843, 4851, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_81 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4851, 4859, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_82 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4859, 4867, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_83 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4867, 4875, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_84 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4875, 4891, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_85 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4891, 4907, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_86 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4907, 4923, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_87 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4923, 4939, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_88 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4939, 4955, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_89 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4955, 4971, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_90 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4971, 4987, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_91 :
    m9t02_04bbaba_odBoxOk 3
      ⟨4987, 5003, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_92 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5003, 5019, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_93 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5019, 5035, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_94 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5035, 5051, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_95 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5051, 5067, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_96 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5067, 5083, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_97 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5083, 5099, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_98 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5099, 5115, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_99 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5115, 5131, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_100 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5131, 5147, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_101 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5147, 5163, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_102 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5163, 5179, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_103 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5179, 5195, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_104 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5195, 5211, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_105 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5211, 5227, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_106 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5227, 5243, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_107 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5243, 5259, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_108 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5259, 5275, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_109 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5275, 5291, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_110 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5291, 5307, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_111 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5307, 5323, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_112 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5323, 5339, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_113 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5339, 5355, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_114 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5355, 5371, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_115 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5371, 5387, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_116 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5387, 5403, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_117 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5403, 5419, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_118 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5419, 5435, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_119 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5435, 5451, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_120 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5451, 5467, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_121 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5467, 5483, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_122 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5483, 5499, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_123 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5499, 5515, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_124 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5515, 5531, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_125 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5531, 5547, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_126 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5547, 5563, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_127 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5563, 5579, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_128 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5579, 5595, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_129 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5595, 5611, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_130 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5611, 5627, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_131 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5627, 5643, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_132 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5643, 5659, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_133 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5659, 5675, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_134 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5675, 5691, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_135 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5691, 5707, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_136 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5707, 5723, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_137 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5723, 5739, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_138 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5739, 5755, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_139 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5755, 5771, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_140 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5771, 5787, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_141 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5787, 5803, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_142 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5803, 5819, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_143 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5819, 5835, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_144 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5835, 5851, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_145 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5851, 5883, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_146 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5883, 5915, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_147 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5915, 5947, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_148 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5947, 5979, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_149 :
    m9t02_04bbaba_odBoxOk 3
      ⟨5979, 6011, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_150 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6011, 6043, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_151 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6043, 6075, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_152 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6075, 6107, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_153 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6107, 6139, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_154 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6139, 6171, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_155 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6171, 6203, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_156 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6203, 6235, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_157 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6235, 6299, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_158 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6299, 6363, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_159 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6363, 6427, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_160 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6427, 6491, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_161 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6491, 6555, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_162 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6555, 6619, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_163 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6619, 6683, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_164 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6683, 6747, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_165 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6747, 6811, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_166 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6811, 6875, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_167 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6875, 6939, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_168 :
    m9t02_04bbaba_odBoxOk 3
      ⟨6939, 7003, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_169 :
    m9t02_04bbaba_odBoxOk 3
      ⟨7003, 7131, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_170 :
    m9t02_04bbaba_odBoxOk 3
      ⟨7131, 7259, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_171 :
    m9t02_04bbaba_odBoxOk 3
      ⟨7259, 7387, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_172 :
    m9t02_04bbaba_odBoxOk 3
      ⟨7387, 7515, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_173 :
    m9t02_04bbaba_odBoxOk 3
      ⟨7515, 7643, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_174 :
    m9t02_04bbaba_odBoxOk 3
      ⟨7643, 7771, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_175 :
    m9t02_04bbaba_odBoxOk 3
      ⟨7771, 7899, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_176 :
    m9t02_04bbaba_odBoxOk 3
      ⟨7899, 8027, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_177 :
    m9t02_04bbaba_odBoxOk 3
      ⟨8027, 8155, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_178 :
    m9t02_04bbaba_odBoxOk 3
      ⟨8155, 8283, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_179 :
    m9t02_04bbaba_odBoxOk 3
      ⟨8283, 8411, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_180 :
    m9t02_04bbaba_odBoxOk 3
      ⟨8411, 8539, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_181 :
    m9t02_04bbaba_odBoxOk 3
      ⟨8539, 8667, 1024, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_182 :
    m9t02_04bbaba_odBoxOk 3
      ⟨8667, 8795, 1024, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_183 :
    m9t02_04bbaba_odBoxOk 3
      ⟨8795, 8923, 1024, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_184 :
    m9t02_04bbaba_odBoxOk 3
      ⟨8923, 9051, 1024, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_185 :
    m9t02_04bbaba_odBoxOk 3
      ⟨9051, 9307, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_186 :
    m9t02_04bbaba_odBoxOk 3
      ⟨9307, 9563, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_187 :
    m9t02_04bbaba_odBoxOk 3
      ⟨9563, 9819, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_188 :
    m9t02_04bbaba_odBoxOk 3
      ⟨9819, 10075, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_189 :
    m9t02_04bbaba_odBoxOk 3
      ⟨10075, 10331, 1024, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_190 :
    m9t02_04bbaba_odBoxOk 3
      ⟨10331, 10587, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_191 :
    m9t02_04bbaba_odBoxOk 3
      ⟨10587, 10843, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_192 :
    m9t02_04bbaba_odBoxOk 3
      ⟨10843, 11099, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_193 :
    m9t02_04bbaba_odBoxOk 3
      ⟨11099, 11355, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_194 :
    m9t02_04bbaba_odBoxOk 3
      ⟨11355, 11611, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_195 :
    m9t02_04bbaba_odBoxOk 3
      ⟨11611, 11867, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_196 :
    m9t02_04bbaba_odBoxOk 3
      ⟨11867, 12123, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_197 :
    m9t02_04bbaba_odBoxOk 3
      ⟨12123, 12379, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_198 :
    m9t02_04bbaba_odBoxOk 3
      ⟨12379, 12635, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_199 :
    m9t02_04bbaba_odBoxOk 3
      ⟨12635, 12891, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_200 :
    m9t02_04bbaba_odBoxOk 3
      ⟨12891, 13147, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_201 :
    m9t02_04bbaba_odBoxOk 3
      ⟨13147, 13403, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_202 :
    m9t02_04bbaba_odBoxOk 3
      ⟨13403, 13659, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_203 :
    m9t02_04bbaba_odBoxOk 3
      ⟨13659, 13915, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_204 :
    m9t02_04bbaba_odBoxOk 3
      ⟨13915, 14171, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_205 :
    m9t02_04bbaba_odBoxOk 3
      ⟨14171, 14427, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_206 :
    m9t02_04bbaba_odBoxOk 3
      ⟨14427, 14683, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_207 :
    m9t02_04bbaba_odBoxOk 3
      ⟨14683, 15195, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_208 :
    m9t02_04bbaba_odBoxOk 3
      ⟨15195, 15707, 1024, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_209 :
    m9t02_04bbaba_odBoxOk 3
      ⟨15707, 16219, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_210 :
    m9t02_04bbaba_odBoxOk 3
      ⟨16219, 16731, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_211 :
    m9t02_04bbaba_odBoxOk 3
      ⟨16731, 17243, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_212 :
    m9t02_04bbaba_odBoxOk 3
      ⟨17243, 17755, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_213 :
    m9t02_04bbaba_odBoxOk 3
      ⟨17755, 18267, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_214 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18267, 18779, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_215 :
    m9t02_04bbaba_odBoxOk 3
      ⟨18779, 19291, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_216 :
    m9t02_04bbaba_odBoxOk 3
      ⟨19291, 19803, 1024, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_217 :
    m9t02_04bbaba_odBoxOk 3
      ⟨19803, 20315, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_218 :
    m9t02_04bbaba_odBoxOk 3
      ⟨20315, 20827, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_219 :
    m9t02_04bbaba_odBoxOk 3
      ⟨20827, 21339, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_220 :
    m9t02_04bbaba_odBoxOk 3
      ⟨21339, 21851, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_221 :
    m9t02_04bbaba_odBoxOk 3
      ⟨21851, 22875, 1024, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_222 :
    m9t02_04bbaba_odBoxOk 3
      ⟨22875, 23899, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_223 :
    m9t02_04bbaba_odBoxOk 3
      ⟨23899, 24923, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_224 :
    m9t02_04bbaba_odBoxOk 3
      ⟨24923, 25947, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_225 :
    m9t02_04bbaba_odBoxOk 3
      ⟨25947, 26971, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_226 :
    m9t02_04bbaba_odBoxOk 3
      ⟨26971, 27995, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_227 :
    m9t02_04bbaba_odBoxOk 3
      ⟨27995, 29019, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_228 :
    m9t02_04bbaba_odBoxOk 3
      ⟨29019, 30043, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_229 :
    m9t02_04bbaba_odBoxOk 3
      ⟨30043, 31067, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_230 :
    m9t02_04bbaba_odBoxOk 3
      ⟨31067, 32091, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_231 :
    m9t02_04bbaba_odBoxOk 3
      ⟨32091, 33115, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_232 :
    m9t02_04bbaba_odBoxOk 3
      ⟨33115, 34139, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_233 :
    m9t02_04bbaba_odBoxOk 3
      ⟨34139, 36187, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_234 :
    m9t02_04bbaba_odBoxOk 3
      ⟨36187, 38235, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_235 :
    m9t02_04bbaba_odBoxOk 3
      ⟨38235, 40283, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_236 :
    m9t02_04bbaba_odBoxOk 3
      ⟨40283, 42331, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_237 :
    m9t02_04bbaba_odBoxOk 3
      ⟨42331, 44379, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_238 :
    m9t02_04bbaba_odBoxOk 3
      ⟨44379, 46427, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_239 :
    m9t02_04bbaba_odBoxOk 3
      ⟨46427, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 3
      48 1
      4731 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 3
      48 1
      4 1 (m9t02_04bbaba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_59 <|
  hr
private theorem m9t02_04bbaba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 3
      48 1
      5451 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 3
      48 1
      4731 1024 (m9t02_04bbaba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_119 <|
  hr
private theorem m9t02_04bbaba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 3
      48 1
      8411 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 3
      48 1
      5451 1024 (m9t02_04bbaba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_179 <|
  hr
private theorem m9t02_04bbaba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 3
      48 1
      8411 1024 m9t02_04bbaba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaba_od3_239 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_04bbaba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaba_pPos m9t02_04bbaba_pNeg m9t02_04bbaba_pPosCol m9t02_04bbaba_pNegCol
      4135 4136 11088 11089 8000 3
      48 1
      4 1 m9t02_04bbaba_od3_boxes = true :=
  m9t02_04bbaba_od3_ok_s0 <|
  m9t02_04bbaba_od3_ok_s1 <|
  m9t02_04bbaba_od3_ok_s2 <|
  m9t02_04bbaba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
