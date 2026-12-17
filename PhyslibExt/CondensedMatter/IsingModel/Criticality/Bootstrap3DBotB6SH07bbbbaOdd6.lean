/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.517656,0.5177]x[1.397875,1.397938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6sh_07bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bbbba_od6_0 :
    b6sh_07bbbba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_1 :
    b6sh_07bbbba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_2 :
    b6sh_07bbbba_odBoxOk 6
      ⟨57, 58, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_3 :
    b6sh_07bbbba_odBoxOk 6
      ⟨58, 59, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_4 :
    b6sh_07bbbba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_5 :
    b6sh_07bbbba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_6 :
    b6sh_07bbbba_odBoxOk 6
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_7 :
    b6sh_07bbbba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_8 :
    b6sh_07bbbba_odBoxOk 6
      ⟨122, 123, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_9 :
    b6sh_07bbbba_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_10 :
    b6sh_07bbbba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_11 :
    b6sh_07bbbba_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_12 :
    b6sh_07bbbba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_13 :
    b6sh_07bbbba_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_14 :
    b6sh_07bbbba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_15 :
    b6sh_07bbbba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_16 :
    b6sh_07bbbba_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_17 :
    b6sh_07bbbba_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_18 :
    b6sh_07bbbba_odBoxOk 6
      ⟨506, 507, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_19 :
    b6sh_07bbbba_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_20 :
    b6sh_07bbbba_odBoxOk 6
      ⟨1015, 1016, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_21 :
    b6sh_07bbbba_odBoxOk 6
      ⟨2032, 2033, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_22 :
    b6sh_07bbbba_odBoxOk 6
      ⟨2033, 2034, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_23 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4068, 4069, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_24 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4069, 4070, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_25 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4070, 4071, 512, 47, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_26 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4071, 4072, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_27 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4072, 4073, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_28 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4073, 4075, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_29 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4075, 4077, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_30 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4077, 4081, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_31 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4081, 4085, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_32 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4085, 4089, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_33 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4089, 4097, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_34 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4097, 4105, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_35 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4105, 4113, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_36 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4113, 4129, 512, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_37 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4129, 4145, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_38 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4145, 4161, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_39 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4161, 4177, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_40 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4177, 4193, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_41 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4193, 4209, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_42 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4209, 4241, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_43 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4241, 4273, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_44 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4273, 4305, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_45 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4305, 4337, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_46 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4337, 4369, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_47 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4369, 4401, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_48 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4401, 4433, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_49 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4433, 4465, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_50 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4465, 4497, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_51 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4497, 4529, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_52 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4529, 4593, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_53 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4593, 4657, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_54 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4657, 4721, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_55 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4721, 4785, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_56 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4785, 4849, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_57 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4849, 4913, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_58 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4913, 4977, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_59 :
    b6sh_07bbbba_odBoxOk 6
      ⟨4977, 5041, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_60 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5041, 5105, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_61 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5105, 5169, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_62 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5169, 5233, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_63 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5233, 5297, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_64 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5297, 5361, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_65 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5361, 5425, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_66 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5425, 5489, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_67 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5489, 5553, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_68 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5553, 5585, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_69 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5585, 5617, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_70 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5617, 5649, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_71 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5649, 5681, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_72 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5681, 5713, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_73 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5713, 5745, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_74 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5745, 5777, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_75 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5777, 5809, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_76 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5809, 5841, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_77 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5841, 5873, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_78 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5873, 5905, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_79 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5905, 5937, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_80 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5937, 5969, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_81 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5969, 5985, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_82 :
    b6sh_07bbbba_odBoxOk 6
      ⟨5985, 6001, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_83 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6001, 6017, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_84 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6017, 6033, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_85 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6033, 6049, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_86 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6049, 6065, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_87 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6065, 6081, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_88 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6081, 6089, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_89 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6089, 6097, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_90 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6097, 6105, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_91 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6105, 6113, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_92 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6113, 6121, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_93 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6121, 6129, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_94 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6129, 6137, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_95 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6137, 6145, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_96 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6145, 6153, 512, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_97 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6153, 6161, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_98 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6161, 6169, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_99 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6169, 6177, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_100 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6177, 6185, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_101 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6185, 6201, 512, 36, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_102 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6201, 6217, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_103 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6217, 6233, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_104 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6233, 6249, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_105 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6249, 6265, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_106 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6265, 6281, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_107 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6281, 6297, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_108 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6297, 6329, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_109 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6329, 6361, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_110 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6361, 6393, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_111 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6393, 6425, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_112 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6425, 6457, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_113 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6457, 6489, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_114 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6489, 6521, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_115 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6521, 6553, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_116 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6553, 6617, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_117 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6617, 6681, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_118 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6681, 6745, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_119 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6745, 6809, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_120 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6809, 6873, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_121 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6873, 6937, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_122 :
    b6sh_07bbbba_odBoxOk 6
      ⟨6937, 7001, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_123 :
    b6sh_07bbbba_odBoxOk 6
      ⟨7001, 7065, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_124 :
    b6sh_07bbbba_odBoxOk 6
      ⟨7065, 7129, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_125 :
    b6sh_07bbbba_odBoxOk 6
      ⟨7129, 7193, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_126 :
    b6sh_07bbbba_odBoxOk 6
      ⟨7193, 7321, 512, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_127 :
    b6sh_07bbbba_odBoxOk 6
      ⟨7321, 7449, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_128 :
    b6sh_07bbbba_odBoxOk 6
      ⟨7449, 7577, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_129 :
    b6sh_07bbbba_odBoxOk 6
      ⟨7577, 7705, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_130 :
    b6sh_07bbbba_odBoxOk 6
      ⟨7705, 7833, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_131 :
    b6sh_07bbbba_odBoxOk 6
      ⟨7833, 7961, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_132 :
    b6sh_07bbbba_odBoxOk 6
      ⟨7961, 8089, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_133 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8089, 8217, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_134 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8217, 8345, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_135 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8345, 8473, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_136 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8473, 8601, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_137 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8601, 8729, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_138 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8729, 8985, 512, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_139 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8985, 9241, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_140 :
    b6sh_07bbbba_odBoxOk 6
      ⟨9241, 9497, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_141 :
    b6sh_07bbbba_odBoxOk 6
      ⟨9497, 9753, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_142 :
    b6sh_07bbbba_odBoxOk 6
      ⟨9753, 10009, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_143 :
    b6sh_07bbbba_odBoxOk 6
      ⟨10009, 10265, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_144 :
    b6sh_07bbbba_odBoxOk 6
      ⟨10265, 10521, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_145 :
    b6sh_07bbbba_odBoxOk 6
      ⟨10521, 10777, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_146 :
    b6sh_07bbbba_odBoxOk 6
      ⟨10777, 11033, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_147 :
    b6sh_07bbbba_odBoxOk 6
      ⟨11033, 11289, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_148 :
    b6sh_07bbbba_odBoxOk 6
      ⟨11289, 11545, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_149 :
    b6sh_07bbbba_odBoxOk 6
      ⟨11545, 11801, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_150 :
    b6sh_07bbbba_odBoxOk 6
      ⟨11801, 12057, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_151 :
    b6sh_07bbbba_odBoxOk 6
      ⟨12057, 12313, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_152 :
    b6sh_07bbbba_odBoxOk 6
      ⟨12313, 12825, 512, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_153 :
    b6sh_07bbbba_odBoxOk 6
      ⟨12825, 13337, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_154 :
    b6sh_07bbbba_odBoxOk 6
      ⟨13337, 13849, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_155 :
    b6sh_07bbbba_odBoxOk 6
      ⟨13849, 14361, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_156 :
    b6sh_07bbbba_odBoxOk 6
      ⟨14361, 14873, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_157 :
    b6sh_07bbbba_odBoxOk 6
      ⟨14873, 15385, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_158 :
    b6sh_07bbbba_odBoxOk 6
      ⟨15385, 15897, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_159 :
    b6sh_07bbbba_odBoxOk 6
      ⟨15897, 16409, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_160 :
    b6sh_07bbbba_odBoxOk 6
      ⟨16409, 16921, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_161 :
    b6sh_07bbbba_odBoxOk 6
      ⟨16921, 17433, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_162 :
    b6sh_07bbbba_odBoxOk 6
      ⟨17433, 17945, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_163 :
    b6sh_07bbbba_odBoxOk 6
      ⟨17945, 18457, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_164 :
    b6sh_07bbbba_odBoxOk 6
      ⟨18457, 18969, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_165 :
    b6sh_07bbbba_odBoxOk 6
      ⟨18969, 19481, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_166 :
    b6sh_07bbbba_odBoxOk 6
      ⟨19481, 19993, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_167 :
    b6sh_07bbbba_odBoxOk 6
      ⟨19993, 21017, 512, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_168 :
    b6sh_07bbbba_odBoxOk 6
      ⟨21017, 22041, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_169 :
    b6sh_07bbbba_odBoxOk 6
      ⟨22041, 23065, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_170 :
    b6sh_07bbbba_odBoxOk 6
      ⟨46130, 47641, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_171 :
    b6sh_07bbbba_odBoxOk 6
      ⟨47641, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 6
      48 1
      5041 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 6
      48 1
      7 1 (b6sh_07bbbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_59 <|
  hr
private theorem b6sh_07bbbba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 6
      48 1
      6809 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 6
      48 1
      5041 512 (b6sh_07bbbba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_119 <|
  hr
private theorem b6sh_07bbbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 6
      48 1
      6809 512 b6sh_07bbbba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od6_171 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_07bbbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 6
      48 1
      7 1 b6sh_07bbbba_od6_boxes = true :=
  b6sh_07bbbba_od6_ok_s0 <|
  b6sh_07bbbba_od6_ok_s1 <|
  b6sh_07bbbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
