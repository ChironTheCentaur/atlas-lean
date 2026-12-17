/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB401bbaCore

/-!
# Mixed Odd Chunk 2 for `[0.5177,0.5184]x[1.3275,1.32875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b4_01bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_01bba_od2_0 :
    b4_01bba_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_1 :
    b4_01bba_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_2 :
    b4_01bba_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_3 :
    b4_01bba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_4 :
    b4_01bba_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_5 :
    b4_01bba_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_6 :
    b4_01bba_odBoxOk 2
      ⟨55, 56, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_7 :
    b4_01bba_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_8 :
    b4_01bba_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_9 :
    b4_01bba_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_10 :
    b4_01bba_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_11 :
    b4_01bba_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_12 :
    b4_01bba_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_13 :
    b4_01bba_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_14 :
    b4_01bba_odBoxOk 2
      ⟨119, 120, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_15 :
    b4_01bba_odBoxOk 2
      ⟨120, 121, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_16 :
    b4_01bba_odBoxOk 2
      ⟨121, 122, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_17 :
    b4_01bba_odBoxOk 2
      ⟨122, 123, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_18 :
    b4_01bba_odBoxOk 2
      ⟨123, 124, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_19 :
    b4_01bba_odBoxOk 2
      ⟨124, 125, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_20 :
    b4_01bba_odBoxOk 2
      ⟨125, 126, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_21 :
    b4_01bba_odBoxOk 2
      ⟨126, 127, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_22 :
    b4_01bba_odBoxOk 2
      ⟨127, 128, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_23 :
    b4_01bba_odBoxOk 2
      ⟨128, 129, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_24 :
    b4_01bba_odBoxOk 2
      ⟨129, 130, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_25 :
    b4_01bba_odBoxOk 2
      ⟨130, 131, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_26 :
    b4_01bba_odBoxOk 2
      ⟨131, 132, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_27 :
    b4_01bba_odBoxOk 2
      ⟨132, 133, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_28 :
    b4_01bba_odBoxOk 2
      ⟨133, 134, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_29 :
    b4_01bba_odBoxOk 2
      ⟨134, 135, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_30 :
    b4_01bba_odBoxOk 2
      ⟨135, 136, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_31 :
    b4_01bba_odBoxOk 2
      ⟨136, 137, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_32 :
    b4_01bba_odBoxOk 2
      ⟨137, 138, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_33 :
    b4_01bba_odBoxOk 2
      ⟨138, 139, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_34 :
    b4_01bba_odBoxOk 2
      ⟨139, 140, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_35 :
    b4_01bba_odBoxOk 2
      ⟨140, 141, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_36 :
    b4_01bba_odBoxOk 2
      ⟨141, 142, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_37 :
    b4_01bba_odBoxOk 2
      ⟨142, 143, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_38 :
    b4_01bba_odBoxOk 2
      ⟨143, 144, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_39 :
    b4_01bba_odBoxOk 2
      ⟨144, 145, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_40 :
    b4_01bba_odBoxOk 2
      ⟨145, 146, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_41 :
    b4_01bba_odBoxOk 2
      ⟨146, 147, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_42 :
    b4_01bba_odBoxOk 2
      ⟨147, 148, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_43 :
    b4_01bba_odBoxOk 2
      ⟨148, 149, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_44 :
    b4_01bba_odBoxOk 2
      ⟨149, 150, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_45 :
    b4_01bba_odBoxOk 2
      ⟨150, 151, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_46 :
    b4_01bba_odBoxOk 2
      ⟨151, 152, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_47 :
    b4_01bba_odBoxOk 2
      ⟨152, 153, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_48 :
    b4_01bba_odBoxOk 2
      ⟨153, 154, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_49 :
    b4_01bba_odBoxOk 2
      ⟨154, 155, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_50 :
    b4_01bba_odBoxOk 2
      ⟨155, 156, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_51 :
    b4_01bba_odBoxOk 2
      ⟨156, 157, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_52 :
    b4_01bba_odBoxOk 2
      ⟨157, 158, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_53 :
    b4_01bba_odBoxOk 2
      ⟨158, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_54 :
    b4_01bba_odBoxOk 2
      ⟨159, 160, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_55 :
    b4_01bba_odBoxOk 2
      ⟨160, 161, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_56 :
    b4_01bba_odBoxOk 2
      ⟨161, 162, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_57 :
    b4_01bba_odBoxOk 2
      ⟨162, 163, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_58 :
    b4_01bba_odBoxOk 2
      ⟨163, 165, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_59 :
    b4_01bba_odBoxOk 2
      ⟨165, 167, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_60 :
    b4_01bba_odBoxOk 2
      ⟨167, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_61 :
    b4_01bba_odBoxOk 2
      ⟨169, 171, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_62 :
    b4_01bba_odBoxOk 2
      ⟨171, 173, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_63 :
    b4_01bba_odBoxOk 2
      ⟨173, 175, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_64 :
    b4_01bba_odBoxOk 2
      ⟨175, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_65 :
    b4_01bba_odBoxOk 2
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_66 :
    b4_01bba_odBoxOk 2
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_67 :
    b4_01bba_odBoxOk 2
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_68 :
    b4_01bba_odBoxOk 2
      ⟨183, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_69 :
    b4_01bba_odBoxOk 2
      ⟨185, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_70 :
    b4_01bba_odBoxOk 2
      ⟨187, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_71 :
    b4_01bba_odBoxOk 2
      ⟨189, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_72 :
    b4_01bba_odBoxOk 2
      ⟨191, 193, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_73 :
    b4_01bba_odBoxOk 2
      ⟨193, 195, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_74 :
    b4_01bba_odBoxOk 2
      ⟨195, 197, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_75 :
    b4_01bba_odBoxOk 2
      ⟨197, 199, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_76 :
    b4_01bba_odBoxOk 2
      ⟨199, 201, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_77 :
    b4_01bba_odBoxOk 2
      ⟨201, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_78 :
    b4_01bba_odBoxOk 2
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_79 :
    b4_01bba_odBoxOk 2
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_80 :
    b4_01bba_odBoxOk 2
      ⟨207, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_81 :
    b4_01bba_odBoxOk 2
      ⟨209, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_82 :
    b4_01bba_odBoxOk 2
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_83 :
    b4_01bba_odBoxOk 2
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_84 :
    b4_01bba_odBoxOk 2
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_85 :
    b4_01bba_odBoxOk 2
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_86 :
    b4_01bba_odBoxOk 2
      ⟨219, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_87 :
    b4_01bba_odBoxOk 2
      ⟨221, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_88 :
    b4_01bba_odBoxOk 2
      ⟨223, 225, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_89 :
    b4_01bba_odBoxOk 2
      ⟨225, 227, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_90 :
    b4_01bba_odBoxOk 2
      ⟨227, 229, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_91 :
    b4_01bba_odBoxOk 2
      ⟨229, 231, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_92 :
    b4_01bba_odBoxOk 2
      ⟨231, 233, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_93 :
    b4_01bba_odBoxOk 2
      ⟨233, 235, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_94 :
    b4_01bba_odBoxOk 2
      ⟨235, 237, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_95 :
    b4_01bba_odBoxOk 2
      ⟨237, 239, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_96 :
    b4_01bba_odBoxOk 2
      ⟨239, 241, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_97 :
    b4_01bba_odBoxOk 2
      ⟨241, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_98 :
    b4_01bba_odBoxOk 2
      ⟨243, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_99 :
    b4_01bba_odBoxOk 2
      ⟨245, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_100 :
    b4_01bba_odBoxOk 2
      ⟨247, 249, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_101 :
    b4_01bba_odBoxOk 2
      ⟨249, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_102 :
    b4_01bba_odBoxOk 2
      ⟨251, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_103 :
    b4_01bba_odBoxOk 2
      ⟨253, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_104 :
    b4_01bba_odBoxOk 2
      ⟨255, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_105 :
    b4_01bba_odBoxOk 2
      ⟨257, 259, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_106 :
    b4_01bba_odBoxOk 2
      ⟨259, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_107 :
    b4_01bba_odBoxOk 2
      ⟨261, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_108 :
    b4_01bba_odBoxOk 2
      ⟨263, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_109 :
    b4_01bba_odBoxOk 2
      ⟨265, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_110 :
    b4_01bba_odBoxOk 2
      ⟨267, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_111 :
    b4_01bba_odBoxOk 2
      ⟨269, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_112 :
    b4_01bba_odBoxOk 2
      ⟨271, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_113 :
    b4_01bba_odBoxOk 2
      ⟨273, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_114 :
    b4_01bba_odBoxOk 2
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_115 :
    b4_01bba_odBoxOk 2
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_116 :
    b4_01bba_odBoxOk 2
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_117 :
    b4_01bba_odBoxOk 2
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_118 :
    b4_01bba_odBoxOk 2
      ⟨283, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_119 :
    b4_01bba_odBoxOk 2
      ⟨285, 289, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_120 :
    b4_01bba_odBoxOk 2
      ⟨289, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_121 :
    b4_01bba_odBoxOk 2
      ⟨293, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_122 :
    b4_01bba_odBoxOk 2
      ⟨297, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_123 :
    b4_01bba_odBoxOk 2
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_124 :
    b4_01bba_odBoxOk 2
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_125 :
    b4_01bba_odBoxOk 2
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_126 :
    b4_01bba_odBoxOk 2
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_127 :
    b4_01bba_odBoxOk 2
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_128 :
    b4_01bba_odBoxOk 2
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_129 :
    b4_01bba_odBoxOk 2
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_130 :
    b4_01bba_odBoxOk 2
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_131 :
    b4_01bba_odBoxOk 2
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_132 :
    b4_01bba_odBoxOk 2
      ⟨337, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_133 :
    b4_01bba_odBoxOk 2
      ⟨341, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_134 :
    b4_01bba_odBoxOk 2
      ⟨345, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_135 :
    b4_01bba_odBoxOk 2
      ⟨349, 353, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_136 :
    b4_01bba_odBoxOk 2
      ⟨353, 357, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_137 :
    b4_01bba_odBoxOk 2
      ⟨357, 361, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_138 :
    b4_01bba_odBoxOk 2
      ⟨361, 365, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_139 :
    b4_01bba_odBoxOk 2
      ⟨365, 369, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_140 :
    b4_01bba_odBoxOk 2
      ⟨369, 377, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_141 :
    b4_01bba_odBoxOk 2
      ⟨377, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_142 :
    b4_01bba_odBoxOk 2
      ⟨385, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_143 :
    b4_01bba_odBoxOk 2
      ⟨393, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_144 :
    b4_01bba_odBoxOk 2
      ⟨401, 409, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_145 :
    b4_01bba_odBoxOk 2
      ⟨409, 417, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_146 :
    b4_01bba_odBoxOk 2
      ⟨417, 425, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_147 :
    b4_01bba_odBoxOk 2
      ⟨425, 433, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_148 :
    b4_01bba_odBoxOk 2
      ⟨433, 441, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_149 :
    b4_01bba_odBoxOk 2
      ⟨441, 449, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_150 :
    b4_01bba_odBoxOk 2
      ⟨449, 457, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_151 :
    b4_01bba_odBoxOk 2
      ⟨457, 465, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_152 :
    b4_01bba_odBoxOk 2
      ⟨465, 473, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_153 :
    b4_01bba_odBoxOk 2
      ⟨473, 481, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_154 :
    b4_01bba_odBoxOk 2
      ⟨481, 489, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_155 :
    b4_01bba_odBoxOk 2
      ⟨489, 497, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_156 :
    b4_01bba_odBoxOk 2
      ⟨497, 505, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_157 :
    b4_01bba_odBoxOk 2
      ⟨505, 521, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_158 :
    b4_01bba_odBoxOk 2
      ⟨521, 537, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_159 :
    b4_01bba_odBoxOk 2
      ⟨537, 553, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_160 :
    b4_01bba_odBoxOk 2
      ⟨553, 569, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_161 :
    b4_01bba_odBoxOk 2
      ⟨569, 585, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_162 :
    b4_01bba_odBoxOk 2
      ⟨585, 601, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_163 :
    b4_01bba_odBoxOk 2
      ⟨601, 617, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_164 :
    b4_01bba_odBoxOk 2
      ⟨617, 633, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_165 :
    b4_01bba_odBoxOk 2
      ⟨633, 649, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_166 :
    b4_01bba_odBoxOk 2
      ⟨649, 665, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_167 :
    b4_01bba_odBoxOk 2
      ⟨665, 681, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_168 :
    b4_01bba_odBoxOk 2
      ⟨681, 697, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_169 :
    b4_01bba_odBoxOk 2
      ⟨697, 713, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_170 :
    b4_01bba_odBoxOk 2
      ⟨713, 729, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_171 :
    b4_01bba_odBoxOk 2
      ⟨729, 745, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_172 :
    b4_01bba_odBoxOk 2
      ⟨745, 777, 32, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_173 :
    b4_01bba_odBoxOk 2
      ⟨777, 809, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_174 :
    b4_01bba_odBoxOk 2
      ⟨809, 841, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_175 :
    b4_01bba_odBoxOk 2
      ⟨841, 873, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_176 :
    b4_01bba_odBoxOk 2
      ⟨873, 905, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_177 :
    b4_01bba_odBoxOk 2
      ⟨905, 937, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_178 :
    b4_01bba_odBoxOk 2
      ⟨937, 969, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_179 :
    b4_01bba_odBoxOk 2
      ⟨969, 1001, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_180 :
    b4_01bba_odBoxOk 2
      ⟨1001, 1033, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_181 :
    b4_01bba_odBoxOk 2
      ⟨1033, 1065, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_182 :
    b4_01bba_odBoxOk 2
      ⟨1065, 1097, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_183 :
    b4_01bba_odBoxOk 2
      ⟨1097, 1129, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_184 :
    b4_01bba_odBoxOk 2
      ⟨1129, 1161, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_185 :
    b4_01bba_odBoxOk 2
      ⟨1161, 1193, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_186 :
    b4_01bba_odBoxOk 2
      ⟨1193, 1225, 32, 11, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_187 :
    b4_01bba_odBoxOk 2
      ⟨1225, 1289, 32, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_188 :
    b4_01bba_odBoxOk 2
      ⟨1289, 1353, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_189 :
    b4_01bba_odBoxOk 2
      ⟨1353, 1417, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_190 :
    b4_01bba_odBoxOk 2
      ⟨2834, 2953, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_191 :
    b4_01bba_odBoxOk 2
      ⟨2953, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bba_pPos b4_01bba_pNeg b4_01bba_pPosCol b4_01bba_pNegCol
      10354 10368 26550 26575 20000 2
      48 1
      167 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bba_pPos b4_01bba_pNeg b4_01bba_pPosCol b4_01bba_pNegCol
      10354 10368 26550 26575 20000 2
      48 1
      3 1 (b4_01bba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_59 <|
  hr
private theorem b4_01bba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bba_pPos b4_01bba_pNeg b4_01bba_pPosCol b4_01bba_pNegCol
      10354 10368 26550 26575 20000 2
      48 1
      289 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bba_pPos b4_01bba_pNeg b4_01bba_pPosCol b4_01bba_pNegCol
      10354 10368 26550 26575 20000 2
      48 1
      167 32 (b4_01bba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_119 <|
  hr
private theorem b4_01bba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bba_pPos b4_01bba_pNeg b4_01bba_pPosCol b4_01bba_pNegCol
      10354 10368 26550 26575 20000 2
      48 1
      1001 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bba_pPos b4_01bba_pNeg b4_01bba_pPosCol b4_01bba_pNegCol
      10354 10368 26550 26575 20000 2
      48 1
      289 32 (b4_01bba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_179 <|
  hr
private theorem b4_01bba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bba_pPos b4_01bba_pNeg b4_01bba_pPosCol b4_01bba_pNegCol
      10354 10368 26550 26575 20000 2
      48 1
      1001 32 b4_01bba_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bba_od2_191 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_01bba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bba_pPos b4_01bba_pNeg b4_01bba_pPosCol b4_01bba_pNegCol
      10354 10368 26550 26575 20000 2
      48 1
      3 1 b4_01bba_od2_boxes = true :=
  b4_01bba_od2_ok_s0 <|
  b4_01bba_od2_ok_s1 <|
  b4_01bba_od2_ok_s2 <|
  b4_01bba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
