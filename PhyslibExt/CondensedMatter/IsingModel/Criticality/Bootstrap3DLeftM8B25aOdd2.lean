/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B25aCore

/-!
# Mixed Odd Chunk 2 for `[0.516,0.517]x[1.325,1.3275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m8b_25a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_25a_od2_0 :
    m8b_25a_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_1 :
    m8b_25a_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_2 :
    m8b_25a_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_3 :
    m8b_25a_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_4 :
    m8b_25a_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_5 :
    m8b_25a_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_6 :
    m8b_25a_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_7 :
    m8b_25a_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_8 :
    m8b_25a_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_9 :
    m8b_25a_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_10 :
    m8b_25a_odBoxOk 2
      ⟨115, 116, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_11 :
    m8b_25a_odBoxOk 2
      ⟨116, 117, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_12 :
    m8b_25a_odBoxOk 2
      ⟨117, 118, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_13 :
    m8b_25a_odBoxOk 2
      ⟨118, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_14 :
    m8b_25a_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_15 :
    m8b_25a_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_16 :
    m8b_25a_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_17 :
    m8b_25a_odBoxOk 2
      ⟨122, 123, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_18 :
    m8b_25a_odBoxOk 2
      ⟨123, 124, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_19 :
    m8b_25a_odBoxOk 2
      ⟨124, 125, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_20 :
    m8b_25a_odBoxOk 2
      ⟨125, 126, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_21 :
    m8b_25a_odBoxOk 2
      ⟨126, 127, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_22 :
    m8b_25a_odBoxOk 2
      ⟨127, 128, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_23 :
    m8b_25a_odBoxOk 2
      ⟨128, 129, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_24 :
    m8b_25a_odBoxOk 2
      ⟨129, 130, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_25 :
    m8b_25a_odBoxOk 2
      ⟨130, 131, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_26 :
    m8b_25a_odBoxOk 2
      ⟨131, 132, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_27 :
    m8b_25a_odBoxOk 2
      ⟨132, 133, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_28 :
    m8b_25a_odBoxOk 2
      ⟨133, 134, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_29 :
    m8b_25a_odBoxOk 2
      ⟨134, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_30 :
    m8b_25a_odBoxOk 2
      ⟨135, 136, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_31 :
    m8b_25a_odBoxOk 2
      ⟨136, 137, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_32 :
    m8b_25a_odBoxOk 2
      ⟨137, 138, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_33 :
    m8b_25a_odBoxOk 2
      ⟨138, 139, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_34 :
    m8b_25a_odBoxOk 2
      ⟨139, 140, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_35 :
    m8b_25a_odBoxOk 2
      ⟨140, 141, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_36 :
    m8b_25a_odBoxOk 2
      ⟨141, 142, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_37 :
    m8b_25a_odBoxOk 2
      ⟨142, 143, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_38 :
    m8b_25a_odBoxOk 2
      ⟨143, 144, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_39 :
    m8b_25a_odBoxOk 2
      ⟨144, 145, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_40 :
    m8b_25a_odBoxOk 2
      ⟨145, 146, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_41 :
    m8b_25a_odBoxOk 2
      ⟨146, 147, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_42 :
    m8b_25a_odBoxOk 2
      ⟨147, 148, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_43 :
    m8b_25a_odBoxOk 2
      ⟨148, 149, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_44 :
    m8b_25a_odBoxOk 2
      ⟨149, 150, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_45 :
    m8b_25a_odBoxOk 2
      ⟨150, 151, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_46 :
    m8b_25a_odBoxOk 2
      ⟨151, 152, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_47 :
    m8b_25a_odBoxOk 2
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_48 :
    m8b_25a_odBoxOk 2
      ⟨153, 154, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_49 :
    m8b_25a_odBoxOk 2
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_50 :
    m8b_25a_odBoxOk 2
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_51 :
    m8b_25a_odBoxOk 2
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_52 :
    m8b_25a_odBoxOk 2
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_53 :
    m8b_25a_odBoxOk 2
      ⟨158, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_54 :
    m8b_25a_odBoxOk 2
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_55 :
    m8b_25a_odBoxOk 2
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_56 :
    m8b_25a_odBoxOk 2
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_57 :
    m8b_25a_odBoxOk 2
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_58 :
    m8b_25a_odBoxOk 2
      ⟨163, 164, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_59 :
    m8b_25a_odBoxOk 2
      ⟨164, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_60 :
    m8b_25a_odBoxOk 2
      ⟨165, 166, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_61 :
    m8b_25a_odBoxOk 2
      ⟨166, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_62 :
    m8b_25a_odBoxOk 2
      ⟨167, 168, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_63 :
    m8b_25a_odBoxOk 2
      ⟨168, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_64 :
    m8b_25a_odBoxOk 2
      ⟨169, 170, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_65 :
    m8b_25a_odBoxOk 2
      ⟨170, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_66 :
    m8b_25a_odBoxOk 2
      ⟨171, 172, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_67 :
    m8b_25a_odBoxOk 2
      ⟨172, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_68 :
    m8b_25a_odBoxOk 2
      ⟨173, 175, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_69 :
    m8b_25a_odBoxOk 2
      ⟨175, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_70 :
    m8b_25a_odBoxOk 2
      ⟨177, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_71 :
    m8b_25a_odBoxOk 2
      ⟨179, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_72 :
    m8b_25a_odBoxOk 2
      ⟨181, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_73 :
    m8b_25a_odBoxOk 2
      ⟨183, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_74 :
    m8b_25a_odBoxOk 2
      ⟨185, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_75 :
    m8b_25a_odBoxOk 2
      ⟨187, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_76 :
    m8b_25a_odBoxOk 2
      ⟨189, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_77 :
    m8b_25a_odBoxOk 2
      ⟨191, 193, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_78 :
    m8b_25a_odBoxOk 2
      ⟨193, 195, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_79 :
    m8b_25a_odBoxOk 2
      ⟨195, 197, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_80 :
    m8b_25a_odBoxOk 2
      ⟨197, 199, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_81 :
    m8b_25a_odBoxOk 2
      ⟨199, 201, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_82 :
    m8b_25a_odBoxOk 2
      ⟨201, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_83 :
    m8b_25a_odBoxOk 2
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_84 :
    m8b_25a_odBoxOk 2
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_85 :
    m8b_25a_odBoxOk 2
      ⟨207, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_86 :
    m8b_25a_odBoxOk 2
      ⟨209, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_87 :
    m8b_25a_odBoxOk 2
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_88 :
    m8b_25a_odBoxOk 2
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_89 :
    m8b_25a_odBoxOk 2
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_90 :
    m8b_25a_odBoxOk 2
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_91 :
    m8b_25a_odBoxOk 2
      ⟨219, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_92 :
    m8b_25a_odBoxOk 2
      ⟨221, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_93 :
    m8b_25a_odBoxOk 2
      ⟨223, 225, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_94 :
    m8b_25a_odBoxOk 2
      ⟨225, 227, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_95 :
    m8b_25a_odBoxOk 2
      ⟨227, 229, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_96 :
    m8b_25a_odBoxOk 2
      ⟨229, 231, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_97 :
    m8b_25a_odBoxOk 2
      ⟨231, 233, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_98 :
    m8b_25a_odBoxOk 2
      ⟨233, 235, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_99 :
    m8b_25a_odBoxOk 2
      ⟨235, 237, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_100 :
    m8b_25a_odBoxOk 2
      ⟨237, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_101 :
    m8b_25a_odBoxOk 2
      ⟨239, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_102 :
    m8b_25a_odBoxOk 2
      ⟨241, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_103 :
    m8b_25a_odBoxOk 2
      ⟨243, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_104 :
    m8b_25a_odBoxOk 2
      ⟨245, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_105 :
    m8b_25a_odBoxOk 2
      ⟨247, 249, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_106 :
    m8b_25a_odBoxOk 2
      ⟨249, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_107 :
    m8b_25a_odBoxOk 2
      ⟨251, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_108 :
    m8b_25a_odBoxOk 2
      ⟨253, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_109 :
    m8b_25a_odBoxOk 2
      ⟨255, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_110 :
    m8b_25a_odBoxOk 2
      ⟨257, 259, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_111 :
    m8b_25a_odBoxOk 2
      ⟨259, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_112 :
    m8b_25a_odBoxOk 2
      ⟨261, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_113 :
    m8b_25a_odBoxOk 2
      ⟨263, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_114 :
    m8b_25a_odBoxOk 2
      ⟨265, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_115 :
    m8b_25a_odBoxOk 2
      ⟨267, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_116 :
    m8b_25a_odBoxOk 2
      ⟨269, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_117 :
    m8b_25a_odBoxOk 2
      ⟨271, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_118 :
    m8b_25a_odBoxOk 2
      ⟨273, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_119 :
    m8b_25a_odBoxOk 2
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_120 :
    m8b_25a_odBoxOk 2
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_121 :
    m8b_25a_odBoxOk 2
      ⟨279, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_122 :
    m8b_25a_odBoxOk 2
      ⟨283, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_123 :
    m8b_25a_odBoxOk 2
      ⟨287, 291, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_124 :
    m8b_25a_odBoxOk 2
      ⟨291, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_125 :
    m8b_25a_odBoxOk 2
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_126 :
    m8b_25a_odBoxOk 2
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_127 :
    m8b_25a_odBoxOk 2
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_128 :
    m8b_25a_odBoxOk 2
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_129 :
    m8b_25a_odBoxOk 2
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_130 :
    m8b_25a_odBoxOk 2
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_131 :
    m8b_25a_odBoxOk 2
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_132 :
    m8b_25a_odBoxOk 2
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_133 :
    m8b_25a_odBoxOk 2
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_134 :
    m8b_25a_odBoxOk 2
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_135 :
    m8b_25a_odBoxOk 2
      ⟨335, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_136 :
    m8b_25a_odBoxOk 2
      ⟨339, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_137 :
    m8b_25a_odBoxOk 2
      ⟨343, 347, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_138 :
    m8b_25a_odBoxOk 2
      ⟨347, 351, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_139 :
    m8b_25a_odBoxOk 2
      ⟨351, 355, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_140 :
    m8b_25a_odBoxOk 2
      ⟨355, 359, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_141 :
    m8b_25a_odBoxOk 2
      ⟨359, 363, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_142 :
    m8b_25a_odBoxOk 2
      ⟨363, 367, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_143 :
    m8b_25a_odBoxOk 2
      ⟨367, 375, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_144 :
    m8b_25a_odBoxOk 2
      ⟨375, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_145 :
    m8b_25a_odBoxOk 2
      ⟨383, 391, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_146 :
    m8b_25a_odBoxOk 2
      ⟨391, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_147 :
    m8b_25a_odBoxOk 2
      ⟨399, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_148 :
    m8b_25a_odBoxOk 2
      ⟨407, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_149 :
    m8b_25a_odBoxOk 2
      ⟨415, 423, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_150 :
    m8b_25a_odBoxOk 2
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_151 :
    m8b_25a_odBoxOk 2
      ⟨431, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_152 :
    m8b_25a_odBoxOk 2
      ⟨439, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_153 :
    m8b_25a_odBoxOk 2
      ⟨447, 455, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_154 :
    m8b_25a_odBoxOk 2
      ⟨455, 463, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_155 :
    m8b_25a_odBoxOk 2
      ⟨463, 471, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_156 :
    m8b_25a_odBoxOk 2
      ⟨471, 479, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_157 :
    m8b_25a_odBoxOk 2
      ⟨479, 487, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_158 :
    m8b_25a_odBoxOk 2
      ⟨487, 495, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_159 :
    m8b_25a_odBoxOk 2
      ⟨495, 503, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_160 :
    m8b_25a_odBoxOk 2
      ⟨503, 519, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_161 :
    m8b_25a_odBoxOk 2
      ⟨519, 535, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_162 :
    m8b_25a_odBoxOk 2
      ⟨535, 551, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_163 :
    m8b_25a_odBoxOk 2
      ⟨551, 567, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_164 :
    m8b_25a_odBoxOk 2
      ⟨567, 583, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_165 :
    m8b_25a_odBoxOk 2
      ⟨583, 599, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_166 :
    m8b_25a_odBoxOk 2
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_167 :
    m8b_25a_odBoxOk 2
      ⟨615, 631, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_168 :
    m8b_25a_odBoxOk 2
      ⟨631, 647, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_169 :
    m8b_25a_odBoxOk 2
      ⟨647, 663, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_170 :
    m8b_25a_odBoxOk 2
      ⟨663, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_171 :
    m8b_25a_odBoxOk 2
      ⟨679, 695, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_172 :
    m8b_25a_odBoxOk 2
      ⟨695, 711, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_173 :
    m8b_25a_odBoxOk 2
      ⟨711, 727, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_174 :
    m8b_25a_odBoxOk 2
      ⟨727, 743, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_175 :
    m8b_25a_odBoxOk 2
      ⟨743, 759, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_176 :
    m8b_25a_odBoxOk 2
      ⟨759, 791, 32, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_177 :
    m8b_25a_odBoxOk 2
      ⟨791, 823, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_178 :
    m8b_25a_odBoxOk 2
      ⟨823, 855, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_179 :
    m8b_25a_odBoxOk 2
      ⟨855, 887, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_180 :
    m8b_25a_odBoxOk 2
      ⟨887, 919, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_181 :
    m8b_25a_odBoxOk 2
      ⟨919, 951, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_182 :
    m8b_25a_odBoxOk 2
      ⟨951, 983, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_183 :
    m8b_25a_odBoxOk 2
      ⟨983, 1015, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_184 :
    m8b_25a_odBoxOk 2
      ⟨1015, 1047, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_185 :
    m8b_25a_odBoxOk 2
      ⟨1047, 1079, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_186 :
    m8b_25a_odBoxOk 2
      ⟨1079, 1111, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_187 :
    m8b_25a_odBoxOk 2
      ⟨1111, 1143, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_188 :
    m8b_25a_odBoxOk 2
      ⟨1143, 1175, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_189 :
    m8b_25a_odBoxOk 2
      ⟨1175, 1207, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_190 :
    m8b_25a_odBoxOk 2
      ⟨1207, 1239, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_191 :
    m8b_25a_odBoxOk 2
      ⟨1239, 1303, 32, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_192 :
    m8b_25a_odBoxOk 2
      ⟨1303, 1367, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_193 :
    m8b_25a_odBoxOk 2
      ⟨1367, 1431, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_194 :
    m8b_25a_odBoxOk 2
      ⟨2862, 2967, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_195 :
    m8b_25a_odBoxOk 2
      ⟨2967, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_25a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_pPos m8b_25a_pNeg m8b_25a_pPosCol m8b_25a_pNegCol
      1032 1034 2650 2655 2000 2
      48 1
      165 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_pPos m8b_25a_pNeg m8b_25a_pPosCol m8b_25a_pNegCol
      1032 1034 2650 2655 2000 2
      48 1
      3 1 (m8b_25a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_59 <|
  hr
private theorem m8b_25a_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_pPos m8b_25a_pNeg m8b_25a_pPosCol m8b_25a_pNegCol
      1032 1034 2650 2655 2000 2
      48 1
      277 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_pPos m8b_25a_pNeg m8b_25a_pPosCol m8b_25a_pNegCol
      1032 1034 2650 2655 2000 2
      48 1
      165 32 (m8b_25a_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_119 <|
  hr
private theorem m8b_25a_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_pPos m8b_25a_pNeg m8b_25a_pPosCol m8b_25a_pNegCol
      1032 1034 2650 2655 2000 2
      48 1
      887 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_pPos m8b_25a_pNeg m8b_25a_pPosCol m8b_25a_pNegCol
      1032 1034 2650 2655 2000 2
      48 1
      277 32 (m8b_25a_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_179 <|
  hr
private theorem m8b_25a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_pPos m8b_25a_pNeg m8b_25a_pPosCol m8b_25a_pNegCol
      1032 1034 2650 2655 2000 2
      48 1
      887 32 m8b_25a_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_25a_od2_195 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_25a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_pPos m8b_25a_pNeg m8b_25a_pPosCol m8b_25a_pNegCol
      1032 1034 2650 2655 2000 2
      48 1
      3 1 m8b_25a_od2_boxes = true :=
  m8b_25a_od2_ok_s0 <|
  m8b_25a_od2_ok_s1 <|
  m8b_25a_od2_ok_s2 <|
  m8b_25a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
