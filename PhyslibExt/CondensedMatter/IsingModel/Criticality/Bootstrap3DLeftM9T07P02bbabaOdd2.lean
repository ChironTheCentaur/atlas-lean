/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02bbabaCore

/-!
# Mixed Odd Chunk 2 for `[0.516875,0.517]x[1.3965,1.396625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t07p_02bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02bbaba_od2_0 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨24, 25, 8, 45, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_1 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨25, 26, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_2 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨26, 27, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_3 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨54, 55, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_4 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨55, 56, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_5 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨112, 113, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_6 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨113, 114, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_7 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨114, 115, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_8 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_9 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_10 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_11 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_12 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨119, 120, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_13 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_14 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_15 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨122, 123, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_16 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨123, 124, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_17 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨124, 125, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_18 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨250, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_19 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨251, 252, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_20 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨252, 253, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_21 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_22 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_23 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_24 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨256, 257, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_25 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_26 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨516, 517, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_27 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨517, 518, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_28 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_29 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_30 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨520, 521, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_31 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨521, 522, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_32 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨522, 523, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_33 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨1046, 1047, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_34 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨1047, 1048, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_35 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨1048, 1049, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_36 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨1049, 1050, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_37 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨2100, 2101, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_38 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨2101, 2102, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_39 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨2102, 2103, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_40 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4206, 4207, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_41 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4207, 4208, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_42 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4208, 4209, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_43 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4209, 4210, 1024, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_44 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4210, 4211, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_45 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4211, 4212, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_46 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4212, 4213, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_47 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4213, 4215, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_48 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4215, 4217, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_49 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4217, 4219, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_50 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4219, 4223, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_51 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4223, 4227, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_52 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4227, 4231, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_53 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4231, 4235, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_54 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4235, 4243, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_55 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4243, 4251, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_56 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4251, 4259, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_57 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4259, 4267, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_58 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4267, 4275, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_59 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4275, 4283, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_60 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4283, 4299, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_61 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4299, 4315, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_62 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4315, 4331, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_63 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4331, 4347, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_64 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4347, 4363, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_65 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4363, 4379, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_66 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4379, 4395, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_67 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4395, 4411, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_68 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4411, 4427, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_69 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4427, 4443, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_70 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4443, 4475, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_71 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4475, 4507, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_72 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4507, 4539, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_73 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4539, 4571, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_74 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4571, 4603, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_75 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4603, 4635, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_76 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4635, 4667, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_77 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4667, 4699, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_78 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4699, 4731, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_79 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4731, 4763, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_80 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4763, 4795, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_81 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4795, 4827, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_82 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4827, 4859, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_83 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4859, 4891, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_84 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4891, 4923, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_85 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4923, 4955, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_86 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4955, 4987, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_87 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨4987, 5019, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_88 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5019, 5051, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_89 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5051, 5083, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_90 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5083, 5115, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_91 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5115, 5147, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_92 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5147, 5179, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_93 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5179, 5211, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_94 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5211, 5243, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_95 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5243, 5275, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_96 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5275, 5307, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_97 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5307, 5339, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_98 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5339, 5371, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_99 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5371, 5403, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_100 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5403, 5435, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_101 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5435, 5467, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_102 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5467, 5499, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_103 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5499, 5515, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_104 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5515, 5531, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_105 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5531, 5547, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_106 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5547, 5563, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_107 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5563, 5579, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_108 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5579, 5595, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_109 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5595, 5611, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_110 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5611, 5627, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_111 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5627, 5643, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_112 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5643, 5659, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_113 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5659, 5675, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_114 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5675, 5691, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_115 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5691, 5707, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_116 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5707, 5723, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_117 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5723, 5731, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_118 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5731, 5739, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_119 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5739, 5747, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_120 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5747, 5755, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_121 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5755, 5763, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_122 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5763, 5771, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_123 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5771, 5779, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_124 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5779, 5787, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_125 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5787, 5795, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_126 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5795, 5803, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_127 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5803, 5811, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_128 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5811, 5819, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_129 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5819, 5827, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_130 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5827, 5835, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_131 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5835, 5843, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_132 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5843, 5851, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_133 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5851, 5867, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_134 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5867, 5883, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_135 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5883, 5899, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_136 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5899, 5915, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_137 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5915, 5931, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_138 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5931, 5947, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_139 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5947, 5963, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_140 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5963, 5979, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_141 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5979, 5995, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_142 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨5995, 6011, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_143 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6011, 6027, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_144 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6027, 6059, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_145 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6059, 6091, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_146 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6091, 6123, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_147 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6123, 6155, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_148 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6155, 6187, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_149 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6187, 6219, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_150 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6219, 6251, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_151 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6251, 6283, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_152 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6283, 6315, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_153 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6315, 6347, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_154 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6347, 6379, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_155 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6379, 6411, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_156 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6411, 6443, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_157 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6443, 6507, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_158 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6507, 6571, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_159 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6571, 6635, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_160 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6635, 6699, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_161 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6699, 6763, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_162 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6763, 6827, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_163 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6827, 6891, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_164 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6891, 6955, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_165 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨6955, 7019, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_166 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7019, 7083, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_167 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7083, 7147, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_168 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7147, 7211, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_169 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7211, 7275, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_170 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7275, 7339, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_171 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7339, 7403, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_172 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7403, 7467, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_173 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7467, 7531, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_174 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7531, 7595, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_175 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7595, 7659, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_176 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7659, 7787, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_177 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7787, 7915, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_178 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨7915, 8043, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_179 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨8043, 8171, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_180 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨8171, 8299, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_181 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨8299, 8427, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_182 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨8427, 8555, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_183 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨8555, 8683, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_184 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨8683, 8811, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_185 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨8811, 8939, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_186 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨8939, 9067, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_187 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨9067, 9195, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_188 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨9195, 9323, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_189 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨9323, 9451, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_190 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨9451, 9579, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_191 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨9579, 9707, 1024, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_192 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨9707, 9835, 1024, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_193 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨9835, 9963, 1024, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_194 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨9963, 10091, 1024, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_195 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨10091, 10219, 1024, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_196 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨10219, 10347, 1024, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_197 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨10347, 10475, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_198 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨10475, 10603, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_199 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨10603, 10859, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_200 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨10859, 11115, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_201 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨11115, 11371, 1024, 38, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_202 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨11371, 11627, 1024, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_203 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨11627, 11883, 1024, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_204 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨11883, 12139, 1024, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_205 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨12139, 12395, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_206 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨12395, 12651, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_207 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨12651, 12907, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_208 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨12907, 13163, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_209 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨13163, 13419, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_210 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨13419, 13675, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_211 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨13675, 13931, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_212 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨13931, 14187, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_213 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨14187, 14443, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_214 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨14443, 14699, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_215 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨14699, 15211, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_216 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨15211, 15723, 1024, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_217 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨15723, 16235, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_218 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨16235, 16747, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_219 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨16747, 17259, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_220 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨17259, 17771, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_221 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨17771, 18283, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_222 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨18283, 18795, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_223 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨18795, 19307, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_224 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨19307, 19819, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_225 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨19819, 20331, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_226 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨20331, 20843, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_227 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨20843, 21355, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_228 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨21355, 21867, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_229 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨21867, 22891, 1024, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_230 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨22891, 23915, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_231 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨23915, 24939, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_232 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨24939, 25963, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_233 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨25963, 26987, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_234 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨26987, 28011, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_235 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨28011, 29035, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_236 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨29035, 30059, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_237 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨30059, 31083, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_238 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨31083, 32107, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_239 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨32107, 33131, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_240 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨33131, 34155, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_241 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨34155, 35179, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_242 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨35179, 36203, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_243 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨36203, 37227, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_244 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨37227, 39275, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_245 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨39275, 41323, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_246 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨41323, 43371, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_247 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨43371, 45419, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_248 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨90838, 94571, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_249 :
    m9t07p_02bbaba_odBoxOk 2
      ⟨94571, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 2
      48 1
      4283 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 2
      48 1
      3 1 (m9t07p_02bbaba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_59 <|
  hr
private theorem m9t07p_02bbaba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 2
      48 1
      5747 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 2
      48 1
      4283 1024 (m9t07p_02bbaba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_119 <|
  hr
private theorem m9t07p_02bbaba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 2
      48 1
      8171 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 2
      48 1
      5747 1024 (m9t07p_02bbaba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_179 <|
  hr
private theorem m9t07p_02bbaba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 2
      48 1
      33131 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 2
      48 1
      8171 1024 (m9t07p_02bbaba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_239 <|
  hr
private theorem m9t07p_02bbaba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 2
      48 1
      33131 1024 m9t07p_02bbaba_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaba_od2_249 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_02bbaba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaba_pPos m9t07p_02bbaba_pNeg m9t07p_02bbaba_pPosCol m9t07p_02bbaba_pNegCol
      4135 4136 11172 11173 8000 2
      48 1
      3 1 m9t07p_02bbaba_od2_boxes = true :=
  m9t07p_02bbaba_od2_ok_s0 <|
  m9t07p_02bbaba_od2_ok_s1 <|
  m9t07p_02bbaba_od2_ok_s2 <|
  m9t07p_02bbaba_od2_ok_s3 <|
  m9t07p_02bbaba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
