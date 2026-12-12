/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16bbbCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.517]x[1.28375,1.285]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8b_16bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16bbb_od6_0 :
    m8b_16bbb_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_1 :
    m8b_16bbb_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_2 :
    m8b_16bbb_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_3 :
    m8b_16bbb_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_4 :
    m8b_16bbb_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_5 :
    m8b_16bbb_odBoxOk 6
      ⟨117, 118, 16, 41, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_6 :
    m8b_16bbb_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_7 :
    m8b_16bbb_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_8 :
    m8b_16bbb_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_9 :
    m8b_16bbb_odBoxOk 6
      ⟨239, 240, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_10 :
    m8b_16bbb_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_11 :
    m8b_16bbb_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_12 :
    m8b_16bbb_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_13 :
    m8b_16bbb_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_14 :
    m8b_16bbb_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_15 :
    m8b_16bbb_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_16 :
    m8b_16bbb_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_17 :
    m8b_16bbb_odBoxOk 6
      ⟨247, 248, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_18 :
    m8b_16bbb_odBoxOk 6
      ⟨248, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_19 :
    m8b_16bbb_odBoxOk 6
      ⟨249, 250, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_20 :
    m8b_16bbb_odBoxOk 6
      ⟨250, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_21 :
    m8b_16bbb_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_22 :
    m8b_16bbb_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_23 :
    m8b_16bbb_odBoxOk 6
      ⟨253, 254, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_24 :
    m8b_16bbb_odBoxOk 6
      ⟨254, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_25 :
    m8b_16bbb_odBoxOk 6
      ⟨255, 256, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_26 :
    m8b_16bbb_odBoxOk 6
      ⟨128, 129, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_27 :
    m8b_16bbb_odBoxOk 6
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_28 :
    m8b_16bbb_odBoxOk 6
      ⟨130, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_29 :
    m8b_16bbb_odBoxOk 6
      ⟨131, 132, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_30 :
    m8b_16bbb_odBoxOk 6
      ⟨132, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_31 :
    m8b_16bbb_odBoxOk 6
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_32 :
    m8b_16bbb_odBoxOk 6
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_33 :
    m8b_16bbb_odBoxOk 6
      ⟨135, 136, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_34 :
    m8b_16bbb_odBoxOk 6
      ⟨136, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_35 :
    m8b_16bbb_odBoxOk 6
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_36 :
    m8b_16bbb_odBoxOk 6
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_37 :
    m8b_16bbb_odBoxOk 6
      ⟨139, 140, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_38 :
    m8b_16bbb_odBoxOk 6
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_39 :
    m8b_16bbb_odBoxOk 6
      ⟨141, 142, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_40 :
    m8b_16bbb_odBoxOk 6
      ⟨142, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_41 :
    m8b_16bbb_odBoxOk 6
      ⟨143, 144, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_42 :
    m8b_16bbb_odBoxOk 6
      ⟨144, 145, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_43 :
    m8b_16bbb_odBoxOk 6
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_44 :
    m8b_16bbb_odBoxOk 6
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_45 :
    m8b_16bbb_odBoxOk 6
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_46 :
    m8b_16bbb_odBoxOk 6
      ⟨74, 75, 8, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_47 :
    m8b_16bbb_odBoxOk 6
      ⟨75, 76, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_48 :
    m8b_16bbb_odBoxOk 6
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_49 :
    m8b_16bbb_odBoxOk 6
      ⟨77, 78, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_50 :
    m8b_16bbb_odBoxOk 6
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_51 :
    m8b_16bbb_odBoxOk 6
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_52 :
    m8b_16bbb_odBoxOk 6
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_53 :
    m8b_16bbb_odBoxOk 6
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_54 :
    m8b_16bbb_odBoxOk 6
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_55 :
    m8b_16bbb_odBoxOk 6
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_56 :
    m8b_16bbb_odBoxOk 6
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_57 :
    m8b_16bbb_odBoxOk 6
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_58 :
    m8b_16bbb_odBoxOk 6
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_59 :
    m8b_16bbb_odBoxOk 6
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_60 :
    m8b_16bbb_odBoxOk 6
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_61 :
    m8b_16bbb_odBoxOk 6
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_62 :
    m8b_16bbb_odBoxOk 6
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_63 :
    m8b_16bbb_odBoxOk 6
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_64 :
    m8b_16bbb_odBoxOk 6
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_65 :
    m8b_16bbb_odBoxOk 6
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_66 :
    m8b_16bbb_odBoxOk 6
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_67 :
    m8b_16bbb_odBoxOk 6
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_68 :
    m8b_16bbb_odBoxOk 6
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_69 :
    m8b_16bbb_odBoxOk 6
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_70 :
    m8b_16bbb_odBoxOk 6
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_71 :
    m8b_16bbb_odBoxOk 6
      ⟨99, 100, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_72 :
    m8b_16bbb_odBoxOk 6
      ⟨100, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_73 :
    m8b_16bbb_odBoxOk 6
      ⟨101, 102, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_74 :
    m8b_16bbb_odBoxOk 6
      ⟨102, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_75 :
    m8b_16bbb_odBoxOk 6
      ⟨103, 104, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_76 :
    m8b_16bbb_odBoxOk 6
      ⟨104, 105, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_77 :
    m8b_16bbb_odBoxOk 6
      ⟨105, 106, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_78 :
    m8b_16bbb_odBoxOk 6
      ⟨106, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_79 :
    m8b_16bbb_odBoxOk 6
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_80 :
    m8b_16bbb_odBoxOk 6
      ⟨108, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_81 :
    m8b_16bbb_odBoxOk 6
      ⟨109, 111, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_82 :
    m8b_16bbb_odBoxOk 6
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_83 :
    m8b_16bbb_odBoxOk 6
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_84 :
    m8b_16bbb_odBoxOk 6
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_85 :
    m8b_16bbb_odBoxOk 6
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_86 :
    m8b_16bbb_odBoxOk 6
      ⟨119, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_87 :
    m8b_16bbb_odBoxOk 6
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_88 :
    m8b_16bbb_odBoxOk 6
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_89 :
    m8b_16bbb_odBoxOk 6
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_90 :
    m8b_16bbb_odBoxOk 6
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_91 :
    m8b_16bbb_odBoxOk 6
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_92 :
    m8b_16bbb_odBoxOk 6
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_93 :
    m8b_16bbb_odBoxOk 6
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_94 :
    m8b_16bbb_odBoxOk 6
      ⟨135, 137, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_95 :
    m8b_16bbb_odBoxOk 6
      ⟨137, 139, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_96 :
    m8b_16bbb_odBoxOk 6
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_97 :
    m8b_16bbb_odBoxOk 6
      ⟨141, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_98 :
    m8b_16bbb_odBoxOk 6
      ⟨143, 147, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_99 :
    m8b_16bbb_odBoxOk 6
      ⟨147, 151, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_100 :
    m8b_16bbb_odBoxOk 6
      ⟨151, 155, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_101 :
    m8b_16bbb_odBoxOk 6
      ⟨155, 159, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_102 :
    m8b_16bbb_odBoxOk 6
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_103 :
    m8b_16bbb_odBoxOk 6
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_104 :
    m8b_16bbb_odBoxOk 6
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_105 :
    m8b_16bbb_odBoxOk 6
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_106 :
    m8b_16bbb_odBoxOk 6
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_107 :
    m8b_16bbb_odBoxOk 6
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_108 :
    m8b_16bbb_odBoxOk 6
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_109 :
    m8b_16bbb_odBoxOk 6
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_110 :
    m8b_16bbb_odBoxOk 6
      ⟨191, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_111 :
    m8b_16bbb_odBoxOk 6
      ⟨195, 199, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_112 :
    m8b_16bbb_odBoxOk 6
      ⟨199, 203, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_113 :
    m8b_16bbb_odBoxOk 6
      ⟨203, 211, 8, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_114 :
    m8b_16bbb_odBoxOk 6
      ⟨211, 219, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_115 :
    m8b_16bbb_odBoxOk 6
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_116 :
    m8b_16bbb_odBoxOk 6
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_117 :
    m8b_16bbb_odBoxOk 6
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_118 :
    m8b_16bbb_odBoxOk 6
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_119 :
    m8b_16bbb_odBoxOk 6
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_120 :
    m8b_16bbb_odBoxOk 6
      ⟨259, 267, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_121 :
    m8b_16bbb_odBoxOk 6
      ⟨267, 275, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_122 :
    m8b_16bbb_odBoxOk 6
      ⟨275, 283, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_123 :
    m8b_16bbb_odBoxOk 6
      ⟨283, 291, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_124 :
    m8b_16bbb_odBoxOk 6
      ⟨291, 299, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_125 :
    m8b_16bbb_odBoxOk 6
      ⟨299, 307, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_126 :
    m8b_16bbb_odBoxOk 6
      ⟨307, 315, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_127 :
    m8b_16bbb_odBoxOk 6
      ⟨315, 331, 8, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_128 :
    m8b_16bbb_odBoxOk 6
      ⟨331, 347, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_129 :
    m8b_16bbb_odBoxOk 6
      ⟨347, 363, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_130 :
    m8b_16bbb_odBoxOk 6
      ⟨726, 747, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_131 :
    m8b_16bbb_odBoxOk 6
      ⟨747, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bbb_pPos m8b_16bbb_pNeg m8b_16bbb_pPosCol m8b_16bbb_pNegCol
      2066 2068 5135 5140 4000 6
      48 1
      88 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bbb_pPos m8b_16bbb_pNeg m8b_16bbb_pPosCol m8b_16bbb_pNegCol
      2066 2068 5135 5140 4000 6
      48 1
      7 1 (m8b_16bbb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_59 <|
  hr
private theorem m8b_16bbb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bbb_pPos m8b_16bbb_pNeg m8b_16bbb_pPosCol m8b_16bbb_pNegCol
      2066 2068 5135 5140 4000 6
      48 1
      259 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bbb_pPos m8b_16bbb_pNeg m8b_16bbb_pPosCol m8b_16bbb_pNegCol
      2066 2068 5135 5140 4000 6
      48 1
      88 8 (m8b_16bbb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_119 <|
  hr
private theorem m8b_16bbb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bbb_pPos m8b_16bbb_pNeg m8b_16bbb_pPosCol m8b_16bbb_pNegCol
      2066 2068 5135 5140 4000 6
      48 1
      259 8 m8b_16bbb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od6_131 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16bbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bbb_pPos m8b_16bbb_pNeg m8b_16bbb_pPosCol m8b_16bbb_pNegCol
      2066 2068 5135 5140 4000 6
      48 1
      7 1 m8b_16bbb_od6_boxes = true :=
  m8b_16bbb_od6_ok_s0 <|
  m8b_16bbb_od6_ok_s1 <|
  m8b_16bbb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
