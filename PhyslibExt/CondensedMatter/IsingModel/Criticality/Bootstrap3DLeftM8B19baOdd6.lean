/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B19baCore

/-!
# Mixed Odd Chunk 6 for `[0.516,0.517]x[1.2975,1.29875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8b_19ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_19ba_od6_0 :
    m8b_19ba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_1 :
    m8b_19ba_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_2 :
    m8b_19ba_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_3 :
    m8b_19ba_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_4 :
    m8b_19ba_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_5 :
    m8b_19ba_odBoxOk 6
      ⟨234, 235, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_6 :
    m8b_19ba_odBoxOk 6
      ⟨235, 236, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_7 :
    m8b_19ba_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_8 :
    m8b_19ba_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_9 :
    m8b_19ba_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_10 :
    m8b_19ba_odBoxOk 6
      ⟨239, 240, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_11 :
    m8b_19ba_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_12 :
    m8b_19ba_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_13 :
    m8b_19ba_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_14 :
    m8b_19ba_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_15 :
    m8b_19ba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_16 :
    m8b_19ba_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_17 :
    m8b_19ba_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_18 :
    m8b_19ba_odBoxOk 6
      ⟨247, 248, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_19 :
    m8b_19ba_odBoxOk 6
      ⟨248, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_20 :
    m8b_19ba_odBoxOk 6
      ⟨249, 250, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_21 :
    m8b_19ba_odBoxOk 6
      ⟨250, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_22 :
    m8b_19ba_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_23 :
    m8b_19ba_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_24 :
    m8b_19ba_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_25 :
    m8b_19ba_odBoxOk 6
      ⟨254, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_26 :
    m8b_19ba_odBoxOk 6
      ⟨255, 256, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_27 :
    m8b_19ba_odBoxOk 6
      ⟨128, 129, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_28 :
    m8b_19ba_odBoxOk 6
      ⟨129, 130, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_29 :
    m8b_19ba_odBoxOk 6
      ⟨130, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_30 :
    m8b_19ba_odBoxOk 6
      ⟨131, 132, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_31 :
    m8b_19ba_odBoxOk 6
      ⟨132, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_32 :
    m8b_19ba_odBoxOk 6
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_33 :
    m8b_19ba_odBoxOk 6
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_34 :
    m8b_19ba_odBoxOk 6
      ⟨135, 136, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_35 :
    m8b_19ba_odBoxOk 6
      ⟨136, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_36 :
    m8b_19ba_odBoxOk 6
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_37 :
    m8b_19ba_odBoxOk 6
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_38 :
    m8b_19ba_odBoxOk 6
      ⟨139, 140, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_39 :
    m8b_19ba_odBoxOk 6
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_40 :
    m8b_19ba_odBoxOk 6
      ⟨141, 142, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_41 :
    m8b_19ba_odBoxOk 6
      ⟨142, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_42 :
    m8b_19ba_odBoxOk 6
      ⟨143, 144, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_43 :
    m8b_19ba_odBoxOk 6
      ⟨144, 145, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_44 :
    m8b_19ba_odBoxOk 6
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_45 :
    m8b_19ba_odBoxOk 6
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_46 :
    m8b_19ba_odBoxOk 6
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_47 :
    m8b_19ba_odBoxOk 6
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_48 :
    m8b_19ba_odBoxOk 6
      ⟨149, 151, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_49 :
    m8b_19ba_odBoxOk 6
      ⟨151, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_50 :
    m8b_19ba_odBoxOk 6
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_51 :
    m8b_19ba_odBoxOk 6
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_52 :
    m8b_19ba_odBoxOk 6
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_53 :
    m8b_19ba_odBoxOk 6
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_54 :
    m8b_19ba_odBoxOk 6
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_55 :
    m8b_19ba_odBoxOk 6
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_56 :
    m8b_19ba_odBoxOk 6
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_57 :
    m8b_19ba_odBoxOk 6
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_58 :
    m8b_19ba_odBoxOk 6
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_59 :
    m8b_19ba_odBoxOk 6
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_60 :
    m8b_19ba_odBoxOk 6
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_61 :
    m8b_19ba_odBoxOk 6
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_62 :
    m8b_19ba_odBoxOk 6
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_63 :
    m8b_19ba_odBoxOk 6
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_64 :
    m8b_19ba_odBoxOk 6
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_65 :
    m8b_19ba_odBoxOk 6
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_66 :
    m8b_19ba_odBoxOk 6
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_67 :
    m8b_19ba_odBoxOk 6
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_68 :
    m8b_19ba_odBoxOk 6
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_69 :
    m8b_19ba_odBoxOk 6
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_70 :
    m8b_19ba_odBoxOk 6
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_71 :
    m8b_19ba_odBoxOk 6
      ⟨195, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_72 :
    m8b_19ba_odBoxOk 6
      ⟨197, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_73 :
    m8b_19ba_odBoxOk 6
      ⟨199, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_74 :
    m8b_19ba_odBoxOk 6
      ⟨201, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_75 :
    m8b_19ba_odBoxOk 6
      ⟨203, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_76 :
    m8b_19ba_odBoxOk 6
      ⟨205, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_77 :
    m8b_19ba_odBoxOk 6
      ⟨207, 209, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_78 :
    m8b_19ba_odBoxOk 6
      ⟨209, 211, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_79 :
    m8b_19ba_odBoxOk 6
      ⟨211, 213, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_80 :
    m8b_19ba_odBoxOk 6
      ⟨213, 215, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_81 :
    m8b_19ba_odBoxOk 6
      ⟨215, 217, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_82 :
    m8b_19ba_odBoxOk 6
      ⟨217, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_83 :
    m8b_19ba_odBoxOk 6
      ⟨219, 223, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_84 :
    m8b_19ba_odBoxOk 6
      ⟨223, 227, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_85 :
    m8b_19ba_odBoxOk 6
      ⟨227, 231, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_86 :
    m8b_19ba_odBoxOk 6
      ⟨231, 235, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_87 :
    m8b_19ba_odBoxOk 6
      ⟨235, 239, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_88 :
    m8b_19ba_odBoxOk 6
      ⟨239, 243, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_89 :
    m8b_19ba_odBoxOk 6
      ⟨243, 247, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_90 :
    m8b_19ba_odBoxOk 6
      ⟨247, 251, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_91 :
    m8b_19ba_odBoxOk 6
      ⟨251, 255, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_92 :
    m8b_19ba_odBoxOk 6
      ⟨255, 259, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_93 :
    m8b_19ba_odBoxOk 6
      ⟨259, 263, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_94 :
    m8b_19ba_odBoxOk 6
      ⟨263, 267, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_95 :
    m8b_19ba_odBoxOk 6
      ⟨267, 271, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_96 :
    m8b_19ba_odBoxOk 6
      ⟨271, 275, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_97 :
    m8b_19ba_odBoxOk 6
      ⟨275, 279, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_98 :
    m8b_19ba_odBoxOk 6
      ⟨279, 283, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_99 :
    m8b_19ba_odBoxOk 6
      ⟨283, 287, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_100 :
    m8b_19ba_odBoxOk 6
      ⟨287, 295, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_101 :
    m8b_19ba_odBoxOk 6
      ⟨295, 303, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_102 :
    m8b_19ba_odBoxOk 6
      ⟨303, 311, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_103 :
    m8b_19ba_odBoxOk 6
      ⟨311, 319, 16, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_104 :
    m8b_19ba_odBoxOk 6
      ⟨319, 327, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_105 :
    m8b_19ba_odBoxOk 6
      ⟨327, 335, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_106 :
    m8b_19ba_odBoxOk 6
      ⟨335, 343, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_107 :
    m8b_19ba_odBoxOk 6
      ⟨343, 351, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_108 :
    m8b_19ba_odBoxOk 6
      ⟨351, 359, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_109 :
    m8b_19ba_odBoxOk 6
      ⟨359, 367, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_110 :
    m8b_19ba_odBoxOk 6
      ⟨367, 375, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_111 :
    m8b_19ba_odBoxOk 6
      ⟨375, 383, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_112 :
    m8b_19ba_odBoxOk 6
      ⟨383, 391, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_113 :
    m8b_19ba_odBoxOk 6
      ⟨391, 399, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_114 :
    m8b_19ba_odBoxOk 6
      ⟨399, 407, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_115 :
    m8b_19ba_odBoxOk 6
      ⟨407, 423, 16, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_116 :
    m8b_19ba_odBoxOk 6
      ⟨423, 439, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_117 :
    m8b_19ba_odBoxOk 6
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_118 :
    m8b_19ba_odBoxOk 6
      ⟨455, 471, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_119 :
    m8b_19ba_odBoxOk 6
      ⟨471, 487, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_120 :
    m8b_19ba_odBoxOk 6
      ⟨487, 503, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_121 :
    m8b_19ba_odBoxOk 6
      ⟨503, 519, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_122 :
    m8b_19ba_odBoxOk 6
      ⟨519, 535, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_123 :
    m8b_19ba_odBoxOk 6
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_124 :
    m8b_19ba_odBoxOk 6
      ⟨551, 567, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_125 :
    m8b_19ba_odBoxOk 6
      ⟨567, 583, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_126 :
    m8b_19ba_odBoxOk 6
      ⟨583, 599, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_127 :
    m8b_19ba_odBoxOk 6
      ⟨599, 615, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_128 :
    m8b_19ba_odBoxOk 6
      ⟨615, 631, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_129 :
    m8b_19ba_odBoxOk 6
      ⟨631, 663, 16, 9, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_130 :
    m8b_19ba_odBoxOk 6
      ⟨663, 695, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_131 :
    m8b_19ba_odBoxOk 6
      ⟨695, 727, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_132 :
    m8b_19ba_odBoxOk 6
      ⟨1454, 1495, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_133 :
    m8b_19ba_odBoxOk 6
      ⟨1495, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_19ba_pPos m8b_19ba_pNeg m8b_19ba_pPosCol m8b_19ba_pNegCol
      2064 2068 5190 5195 4000 6
      48 1
      173 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_19ba_pPos m8b_19ba_pNeg m8b_19ba_pPosCol m8b_19ba_pNegCol
      2064 2068 5190 5195 4000 6
      48 1
      7 1 (m8b_19ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_59 <|
  hr
private theorem m8b_19ba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_19ba_pPos m8b_19ba_pNeg m8b_19ba_pPosCol m8b_19ba_pNegCol
      2064 2068 5190 5195 4000 6
      48 1
      487 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_19ba_pPos m8b_19ba_pNeg m8b_19ba_pPosCol m8b_19ba_pNegCol
      2064 2068 5190 5195 4000 6
      48 1
      173 16 (m8b_19ba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_119 <|
  hr
private theorem m8b_19ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_19ba_pPos m8b_19ba_pNeg m8b_19ba_pPosCol m8b_19ba_pNegCol
      2064 2068 5190 5195 4000 6
      48 1
      487 16 m8b_19ba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od6_133 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_19ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_19ba_pPos m8b_19ba_pNeg m8b_19ba_pPosCol m8b_19ba_pNegCol
      2064 2068 5190 5195 4000 6
      48 1
      7 1 m8b_19ba_od6_boxes = true :=
  m8b_19ba_od6_ok_s0 <|
  m8b_19ba_od6_ok_s1 <|
  m8b_19ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
