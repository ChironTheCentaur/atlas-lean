/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03bbaCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.517]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t07q_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03bba_od6_0 :
    m9t07q_03bba_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_1 :
    m9t07q_03bba_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_2 :
    m9t07q_03bba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_3 :
    m9t07q_03bba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_4 :
    m9t07q_03bba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_5 :
    m9t07q_03bba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_6 :
    m9t07q_03bba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_7 :
    m9t07q_03bba_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_8 :
    m9t07q_03bba_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_9 :
    m9t07q_03bba_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_10 :
    m9t07q_03bba_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_11 :
    m9t07q_03bba_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_12 :
    m9t07q_03bba_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_13 :
    m9t07q_03bba_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_14 :
    m9t07q_03bba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_15 :
    m9t07q_03bba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_16 :
    m9t07q_03bba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_17 :
    m9t07q_03bba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_18 :
    m9t07q_03bba_odBoxOk 6
      ⟨250, 251, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_19 :
    m9t07q_03bba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_20 :
    m9t07q_03bba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_21 :
    m9t07q_03bba_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_22 :
    m9t07q_03bba_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_23 :
    m9t07q_03bba_odBoxOk 6
      ⟨506, 507, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_24 :
    m9t07q_03bba_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_25 :
    m9t07q_03bba_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_26 :
    m9t07q_03bba_odBoxOk 6
      ⟨1016, 1017, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_27 :
    m9t07q_03bba_odBoxOk 6
      ⟨2034, 2035, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_28 :
    m9t07q_03bba_odBoxOk 6
      ⟨2035, 2036, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_29 :
    m9t07q_03bba_odBoxOk 6
      ⟨2036, 2037, 256, 47, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_30 :
    m9t07q_03bba_odBoxOk 6
      ⟨4074, 4075, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_31 :
    m9t07q_03bba_odBoxOk 6
      ⟨4075, 4076, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_32 :
    m9t07q_03bba_odBoxOk 6
      ⟨4076, 4077, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_33 :
    m9t07q_03bba_odBoxOk 6
      ⟨4077, 4079, 512, 47, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_34 :
    m9t07q_03bba_odBoxOk 6
      ⟨4079, 4081, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_35 :
    m9t07q_03bba_odBoxOk 6
      ⟨4081, 4083, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_36 :
    m9t07q_03bba_odBoxOk 6
      ⟨4083, 4087, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_37 :
    m9t07q_03bba_odBoxOk 6
      ⟨4087, 4091, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_38 :
    m9t07q_03bba_odBoxOk 6
      ⟨4091, 4095, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_39 :
    m9t07q_03bba_odBoxOk 6
      ⟨4095, 4103, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_40 :
    m9t07q_03bba_odBoxOk 6
      ⟨4103, 4111, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_41 :
    m9t07q_03bba_odBoxOk 6
      ⟨4111, 4119, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_42 :
    m9t07q_03bba_odBoxOk 6
      ⟨4119, 4127, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_43 :
    m9t07q_03bba_odBoxOk 6
      ⟨4127, 4135, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_44 :
    m9t07q_03bba_odBoxOk 6
      ⟨4135, 4151, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_45 :
    m9t07q_03bba_odBoxOk 6
      ⟨4151, 4167, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_46 :
    m9t07q_03bba_odBoxOk 6
      ⟨4167, 4183, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_47 :
    m9t07q_03bba_odBoxOk 6
      ⟨4183, 4199, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_48 :
    m9t07q_03bba_odBoxOk 6
      ⟨4199, 4215, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_49 :
    m9t07q_03bba_odBoxOk 6
      ⟨4215, 4231, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_50 :
    m9t07q_03bba_odBoxOk 6
      ⟨4231, 4247, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_51 :
    m9t07q_03bba_odBoxOk 6
      ⟨4247, 4279, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_52 :
    m9t07q_03bba_odBoxOk 6
      ⟨4279, 4311, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_53 :
    m9t07q_03bba_odBoxOk 6
      ⟨4311, 4343, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_54 :
    m9t07q_03bba_odBoxOk 6
      ⟨4343, 4375, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_55 :
    m9t07q_03bba_odBoxOk 6
      ⟨4375, 4407, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_56 :
    m9t07q_03bba_odBoxOk 6
      ⟨4407, 4439, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_57 :
    m9t07q_03bba_odBoxOk 6
      ⟨4439, 4471, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_58 :
    m9t07q_03bba_odBoxOk 6
      ⟨4471, 4503, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_59 :
    m9t07q_03bba_odBoxOk 6
      ⟨4503, 4535, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_60 :
    m9t07q_03bba_odBoxOk 6
      ⟨4535, 4567, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_61 :
    m9t07q_03bba_odBoxOk 6
      ⟨4567, 4599, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_62 :
    m9t07q_03bba_odBoxOk 6
      ⟨4599, 4631, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_63 :
    m9t07q_03bba_odBoxOk 6
      ⟨4631, 4663, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_64 :
    m9t07q_03bba_odBoxOk 6
      ⟨4663, 4695, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_65 :
    m9t07q_03bba_odBoxOk 6
      ⟨4695, 4727, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_66 :
    m9t07q_03bba_odBoxOk 6
      ⟨4727, 4791, 512, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_67 :
    m9t07q_03bba_odBoxOk 6
      ⟨4791, 4855, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_68 :
    m9t07q_03bba_odBoxOk 6
      ⟨4855, 4919, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_69 :
    m9t07q_03bba_odBoxOk 6
      ⟨4919, 4983, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_70 :
    m9t07q_03bba_odBoxOk 6
      ⟨4983, 5047, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_71 :
    m9t07q_03bba_odBoxOk 6
      ⟨5047, 5111, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_72 :
    m9t07q_03bba_odBoxOk 6
      ⟨5111, 5175, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_73 :
    m9t07q_03bba_odBoxOk 6
      ⟨5175, 5239, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_74 :
    m9t07q_03bba_odBoxOk 6
      ⟨5239, 5303, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_75 :
    m9t07q_03bba_odBoxOk 6
      ⟨5303, 5335, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_76 :
    m9t07q_03bba_odBoxOk 6
      ⟨5335, 5367, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_77 :
    m9t07q_03bba_odBoxOk 6
      ⟨5367, 5399, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_78 :
    m9t07q_03bba_odBoxOk 6
      ⟨5399, 5431, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_79 :
    m9t07q_03bba_odBoxOk 6
      ⟨5431, 5463, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_80 :
    m9t07q_03bba_odBoxOk 6
      ⟨5463, 5495, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_81 :
    m9t07q_03bba_odBoxOk 6
      ⟨5495, 5527, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_82 :
    m9t07q_03bba_odBoxOk 6
      ⟨5527, 5559, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_83 :
    m9t07q_03bba_odBoxOk 6
      ⟨5559, 5591, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_84 :
    m9t07q_03bba_odBoxOk 6
      ⟨5591, 5623, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_85 :
    m9t07q_03bba_odBoxOk 6
      ⟨5623, 5655, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_86 :
    m9t07q_03bba_odBoxOk 6
      ⟨5655, 5687, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_87 :
    m9t07q_03bba_odBoxOk 6
      ⟨5687, 5719, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_88 :
    m9t07q_03bba_odBoxOk 6
      ⟨5719, 5751, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_89 :
    m9t07q_03bba_odBoxOk 6
      ⟨5751, 5783, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_90 :
    m9t07q_03bba_odBoxOk 6
      ⟨5783, 5815, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_91 :
    m9t07q_03bba_odBoxOk 6
      ⟨5815, 5831, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_92 :
    m9t07q_03bba_odBoxOk 6
      ⟨5831, 5847, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_93 :
    m9t07q_03bba_odBoxOk 6
      ⟨5847, 5863, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_94 :
    m9t07q_03bba_odBoxOk 6
      ⟨5863, 5879, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_95 :
    m9t07q_03bba_odBoxOk 6
      ⟨5879, 5895, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_96 :
    m9t07q_03bba_odBoxOk 6
      ⟨5895, 5911, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_97 :
    m9t07q_03bba_odBoxOk 6
      ⟨5911, 5927, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_98 :
    m9t07q_03bba_odBoxOk 6
      ⟨5927, 5943, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_99 :
    m9t07q_03bba_odBoxOk 6
      ⟨5943, 5959, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_100 :
    m9t07q_03bba_odBoxOk 6
      ⟨5959, 5975, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_101 :
    m9t07q_03bba_odBoxOk 6
      ⟨5975, 5991, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_102 :
    m9t07q_03bba_odBoxOk 6
      ⟨5991, 6007, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_103 :
    m9t07q_03bba_odBoxOk 6
      ⟨6007, 6023, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_104 :
    m9t07q_03bba_odBoxOk 6
      ⟨6023, 6039, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_105 :
    m9t07q_03bba_odBoxOk 6
      ⟨6039, 6055, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_106 :
    m9t07q_03bba_odBoxOk 6
      ⟨6055, 6071, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_107 :
    m9t07q_03bba_odBoxOk 6
      ⟨6071, 6087, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_108 :
    m9t07q_03bba_odBoxOk 6
      ⟨6087, 6103, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_109 :
    m9t07q_03bba_odBoxOk 6
      ⟨6103, 6119, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_110 :
    m9t07q_03bba_odBoxOk 6
      ⟨6119, 6135, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_111 :
    m9t07q_03bba_odBoxOk 6
      ⟨6135, 6167, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_112 :
    m9t07q_03bba_odBoxOk 6
      ⟨6167, 6199, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_113 :
    m9t07q_03bba_odBoxOk 6
      ⟨6199, 6231, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_114 :
    m9t07q_03bba_odBoxOk 6
      ⟨6231, 6263, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_115 :
    m9t07q_03bba_odBoxOk 6
      ⟨6263, 6295, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_116 :
    m9t07q_03bba_odBoxOk 6
      ⟨6295, 6327, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_117 :
    m9t07q_03bba_odBoxOk 6
      ⟨6327, 6359, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_118 :
    m9t07q_03bba_odBoxOk 6
      ⟨6359, 6391, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_119 :
    m9t07q_03bba_odBoxOk 6
      ⟨6391, 6423, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_120 :
    m9t07q_03bba_odBoxOk 6
      ⟨6423, 6487, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_121 :
    m9t07q_03bba_odBoxOk 6
      ⟨6487, 6551, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_122 :
    m9t07q_03bba_odBoxOk 6
      ⟨6551, 6615, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_123 :
    m9t07q_03bba_odBoxOk 6
      ⟨6615, 6679, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_124 :
    m9t07q_03bba_odBoxOk 6
      ⟨6679, 6743, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_125 :
    m9t07q_03bba_odBoxOk 6
      ⟨6743, 6807, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_126 :
    m9t07q_03bba_odBoxOk 6
      ⟨6807, 6871, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_127 :
    m9t07q_03bba_odBoxOk 6
      ⟨6871, 6935, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_128 :
    m9t07q_03bba_odBoxOk 6
      ⟨6935, 6999, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_129 :
    m9t07q_03bba_odBoxOk 6
      ⟨6999, 7063, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_130 :
    m9t07q_03bba_odBoxOk 6
      ⟨7063, 7191, 512, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_131 :
    m9t07q_03bba_odBoxOk 6
      ⟨7191, 7319, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_132 :
    m9t07q_03bba_odBoxOk 6
      ⟨7319, 7447, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_133 :
    m9t07q_03bba_odBoxOk 6
      ⟨7447, 7575, 512, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_134 :
    m9t07q_03bba_odBoxOk 6
      ⟨7575, 7703, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_135 :
    m9t07q_03bba_odBoxOk 6
      ⟨7703, 7831, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_136 :
    m9t07q_03bba_odBoxOk 6
      ⟨7831, 7959, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_137 :
    m9t07q_03bba_odBoxOk 6
      ⟨7959, 8087, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_138 :
    m9t07q_03bba_odBoxOk 6
      ⟨8087, 8215, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_139 :
    m9t07q_03bba_odBoxOk 6
      ⟨8215, 8343, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_140 :
    m9t07q_03bba_odBoxOk 6
      ⟨8343, 8471, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_141 :
    m9t07q_03bba_odBoxOk 6
      ⟨8471, 8599, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_142 :
    m9t07q_03bba_odBoxOk 6
      ⟨8599, 8855, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_143 :
    m9t07q_03bba_odBoxOk 6
      ⟨8855, 9111, 512, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_144 :
    m9t07q_03bba_odBoxOk 6
      ⟨9111, 9367, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_145 :
    m9t07q_03bba_odBoxOk 6
      ⟨9367, 9623, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_146 :
    m9t07q_03bba_odBoxOk 6
      ⟨9623, 9879, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_147 :
    m9t07q_03bba_odBoxOk 6
      ⟨9879, 10135, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_148 :
    m9t07q_03bba_odBoxOk 6
      ⟨10135, 10391, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_149 :
    m9t07q_03bba_odBoxOk 6
      ⟨10391, 10647, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_150 :
    m9t07q_03bba_odBoxOk 6
      ⟨10647, 10903, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_151 :
    m9t07q_03bba_odBoxOk 6
      ⟨10903, 11159, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_152 :
    m9t07q_03bba_odBoxOk 6
      ⟨11159, 11415, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_153 :
    m9t07q_03bba_odBoxOk 6
      ⟨11415, 11671, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_154 :
    m9t07q_03bba_odBoxOk 6
      ⟨11671, 11927, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_155 :
    m9t07q_03bba_odBoxOk 6
      ⟨11927, 12439, 512, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_156 :
    m9t07q_03bba_odBoxOk 6
      ⟨12439, 12951, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_157 :
    m9t07q_03bba_odBoxOk 6
      ⟨12951, 13463, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_158 :
    m9t07q_03bba_odBoxOk 6
      ⟨13463, 13975, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_159 :
    m9t07q_03bba_odBoxOk 6
      ⟨13975, 14487, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_160 :
    m9t07q_03bba_odBoxOk 6
      ⟨14487, 14999, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_161 :
    m9t07q_03bba_odBoxOk 6
      ⟨14999, 15511, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_162 :
    m9t07q_03bba_odBoxOk 6
      ⟨15511, 16023, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_163 :
    m9t07q_03bba_odBoxOk 6
      ⟨16023, 16535, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_164 :
    m9t07q_03bba_odBoxOk 6
      ⟨16535, 17047, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_165 :
    m9t07q_03bba_odBoxOk 6
      ⟨17047, 17559, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_166 :
    m9t07q_03bba_odBoxOk 6
      ⟨17559, 18071, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_167 :
    m9t07q_03bba_odBoxOk 6
      ⟨18071, 18583, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_168 :
    m9t07q_03bba_odBoxOk 6
      ⟨18583, 19095, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_169 :
    m9t07q_03bba_odBoxOk 6
      ⟨19095, 20119, 512, 11, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_170 :
    m9t07q_03bba_odBoxOk 6
      ⟨20119, 21143, 512, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_171 :
    m9t07q_03bba_odBoxOk 6
      ⟨21143, 22167, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_172 :
    m9t07q_03bba_odBoxOk 6
      ⟨22167, 23191, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_173 :
    m9t07q_03bba_odBoxOk 6
      ⟨46382, 47767, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_174 :
    m9t07q_03bba_odBoxOk 6
      ⟨47767, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 6
      48 1
      4535 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 6
      48 1
      7 1 (m9t07q_03bba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_59 <|
  hr
private theorem m9t07q_03bba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 6
      48 1
      6423 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 6
      48 1
      4535 512 (m9t07q_03bba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_119 <|
  hr
private theorem m9t07q_03bba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 6
      48 1
      6423 512 m9t07q_03bba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od6_174 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_03bba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 6
      48 1
      7 1 m9t07q_03bba_od6_boxes = true :=
  m9t07q_03bba_od6_ok_s0 <|
  m9t07q_03bba_od6_ok_s1 <|
  m9t07q_03bba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
