/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR103bCore

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.515]x[1.36575,1.3665]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7hr1_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_03b_od6_0 :
    m7hr1_03b_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_1 :
    m7hr1_03b_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_2 :
    m7hr1_03b_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_3 :
    m7hr1_03b_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_4 :
    m7hr1_03b_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_5 :
    m7hr1_03b_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_6 :
    m7hr1_03b_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_7 :
    m7hr1_03b_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_8 :
    m7hr1_03b_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_9 :
    m7hr1_03b_odBoxOk 6
      ⟨243, 244, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_10 :
    m7hr1_03b_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_11 :
    m7hr1_03b_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_12 :
    m7hr1_03b_odBoxOk 6
      ⟨490, 491, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_13 :
    m7hr1_03b_odBoxOk 6
      ⟨982, 983, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_14 :
    m7hr1_03b_odBoxOk 6
      ⟨983, 984, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_15 :
    m7hr1_03b_odBoxOk 6
      ⟨984, 985, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_16 :
    m7hr1_03b_odBoxOk 6
      ⟨985, 986, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_17 :
    m7hr1_03b_odBoxOk 6
      ⟨986, 987, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_18 :
    m7hr1_03b_odBoxOk 6
      ⟨987, 988, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_19 :
    m7hr1_03b_odBoxOk 6
      ⟨494, 495, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_20 :
    m7hr1_03b_odBoxOk 6
      ⟨495, 496, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_21 :
    m7hr1_03b_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_22 :
    m7hr1_03b_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_23 :
    m7hr1_03b_odBoxOk 6
      ⟨249, 250, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_24 :
    m7hr1_03b_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_25 :
    m7hr1_03b_odBoxOk 6
      ⟨251, 252, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_26 :
    m7hr1_03b_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_27 :
    m7hr1_03b_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_28 :
    m7hr1_03b_odBoxOk 6
      ⟨127, 128, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_29 :
    m7hr1_03b_odBoxOk 6
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_30 :
    m7hr1_03b_odBoxOk 6
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_31 :
    m7hr1_03b_odBoxOk 6
      ⟨130, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_32 :
    m7hr1_03b_odBoxOk 6
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_33 :
    m7hr1_03b_odBoxOk 6
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_34 :
    m7hr1_03b_odBoxOk 6
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_35 :
    m7hr1_03b_odBoxOk 6
      ⟨67, 68, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_36 :
    m7hr1_03b_odBoxOk 6
      ⟨68, 69, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_37 :
    m7hr1_03b_odBoxOk 6
      ⟨69, 70, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_38 :
    m7hr1_03b_odBoxOk 6
      ⟨70, 71, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_39 :
    m7hr1_03b_odBoxOk 6
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_40 :
    m7hr1_03b_odBoxOk 6
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_41 :
    m7hr1_03b_odBoxOk 6
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_42 :
    m7hr1_03b_odBoxOk 6
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_43 :
    m7hr1_03b_odBoxOk 6
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_44 :
    m7hr1_03b_odBoxOk 6
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_45 :
    m7hr1_03b_odBoxOk 6
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_46 :
    m7hr1_03b_odBoxOk 6
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_47 :
    m7hr1_03b_odBoxOk 6
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_48 :
    m7hr1_03b_odBoxOk 6
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_49 :
    m7hr1_03b_odBoxOk 6
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_50 :
    m7hr1_03b_odBoxOk 6
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_51 :
    m7hr1_03b_odBoxOk 6
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_52 :
    m7hr1_03b_odBoxOk 6
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_53 :
    m7hr1_03b_odBoxOk 6
      ⟨85, 86, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_54 :
    m7hr1_03b_odBoxOk 6
      ⟨86, 87, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_55 :
    m7hr1_03b_odBoxOk 6
      ⟨87, 88, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_56 :
    m7hr1_03b_odBoxOk 6
      ⟨88, 89, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_57 :
    m7hr1_03b_odBoxOk 6
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_58 :
    m7hr1_03b_odBoxOk 6
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_59 :
    m7hr1_03b_odBoxOk 6
      ⟨180, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_60 :
    m7hr1_03b_odBoxOk 6
      ⟨181, 182, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_61 :
    m7hr1_03b_odBoxOk 6
      ⟨182, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_62 :
    m7hr1_03b_odBoxOk 6
      ⟨183, 184, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_63 :
    m7hr1_03b_odBoxOk 6
      ⟨184, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_64 :
    m7hr1_03b_odBoxOk 6
      ⟨185, 186, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_65 :
    m7hr1_03b_odBoxOk 6
      ⟨186, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_66 :
    m7hr1_03b_odBoxOk 6
      ⟨187, 188, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_67 :
    m7hr1_03b_odBoxOk 6
      ⟨188, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_68 :
    m7hr1_03b_odBoxOk 6
      ⟨189, 190, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_69 :
    m7hr1_03b_odBoxOk 6
      ⟨190, 191, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_70 :
    m7hr1_03b_odBoxOk 6
      ⟨191, 192, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_71 :
    m7hr1_03b_odBoxOk 6
      ⟨192, 193, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_72 :
    m7hr1_03b_odBoxOk 6
      ⟨193, 194, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_73 :
    m7hr1_03b_odBoxOk 6
      ⟨194, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_74 :
    m7hr1_03b_odBoxOk 6
      ⟨195, 196, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_75 :
    m7hr1_03b_odBoxOk 6
      ⟨98, 99, 8, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_76 :
    m7hr1_03b_odBoxOk 6
      ⟨99, 100, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_77 :
    m7hr1_03b_odBoxOk 6
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_78 :
    m7hr1_03b_odBoxOk 6
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_79 :
    m7hr1_03b_odBoxOk 6
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_80 :
    m7hr1_03b_odBoxOk 6
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_81 :
    m7hr1_03b_odBoxOk 6
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_82 :
    m7hr1_03b_odBoxOk 6
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_83 :
    m7hr1_03b_odBoxOk 6
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_84 :
    m7hr1_03b_odBoxOk 6
      ⟨107, 109, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_85 :
    m7hr1_03b_odBoxOk 6
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_86 :
    m7hr1_03b_odBoxOk 6
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_87 :
    m7hr1_03b_odBoxOk 6
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_88 :
    m7hr1_03b_odBoxOk 6
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_89 :
    m7hr1_03b_odBoxOk 6
      ⟨117, 119, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_90 :
    m7hr1_03b_odBoxOk 6
      ⟨119, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_91 :
    m7hr1_03b_odBoxOk 6
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_92 :
    m7hr1_03b_odBoxOk 6
      ⟨123, 127, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_93 :
    m7hr1_03b_odBoxOk 6
      ⟨127, 131, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_94 :
    m7hr1_03b_odBoxOk 6
      ⟨131, 135, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_95 :
    m7hr1_03b_odBoxOk 6
      ⟨135, 139, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_96 :
    m7hr1_03b_odBoxOk 6
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_97 :
    m7hr1_03b_odBoxOk 6
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_98 :
    m7hr1_03b_odBoxOk 6
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_99 :
    m7hr1_03b_odBoxOk 6
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_100 :
    m7hr1_03b_odBoxOk 6
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_101 :
    m7hr1_03b_odBoxOk 6
      ⟨159, 167, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_102 :
    m7hr1_03b_odBoxOk 6
      ⟨167, 175, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_103 :
    m7hr1_03b_odBoxOk 6
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_104 :
    m7hr1_03b_odBoxOk 6
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_105 :
    m7hr1_03b_odBoxOk 6
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_106 :
    m7hr1_03b_odBoxOk 6
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_107 :
    m7hr1_03b_odBoxOk 6
      ⟨207, 215, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_108 :
    m7hr1_03b_odBoxOk 6
      ⟨215, 223, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_109 :
    m7hr1_03b_odBoxOk 6
      ⟨223, 231, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_110 :
    m7hr1_03b_odBoxOk 6
      ⟨231, 247, 8, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_111 :
    m7hr1_03b_odBoxOk 6
      ⟨247, 263, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_112 :
    m7hr1_03b_odBoxOk 6
      ⟨263, 279, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_113 :
    m7hr1_03b_odBoxOk 6
      ⟨279, 295, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_114 :
    m7hr1_03b_odBoxOk 6
      ⟨295, 311, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_115 :
    m7hr1_03b_odBoxOk 6
      ⟨311, 327, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_116 :
    m7hr1_03b_odBoxOk 6
      ⟨327, 343, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_117 :
    m7hr1_03b_odBoxOk 6
      ⟨343, 359, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_118 :
    m7hr1_03b_odBoxOk 6
      ⟨359, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 6
      48 1
      181 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 6
      48 1
      7 1 (m7hr1_03b_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_59 <|
  hr
private theorem m7hr1_03b_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 6
      48 1
      181 16 m7hr1_03b_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od6_118 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr1_03b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 6
      48 1
      7 1 m7hr1_03b_od6_boxes = true :=
  m7hr1_03b_od6_ok_s0 <|
  m7hr1_03b_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
