/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.320625,1.32125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b4_00ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababb_od6_0 :
    b4_00ababb_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_1 :
    b4_00ababb_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_2 :
    b4_00ababb_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_3 :
    b4_00ababb_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_4 :
    b4_00ababb_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_5 :
    b4_00ababb_odBoxOk 6
      ⟨234, 235, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_6 :
    b4_00ababb_odBoxOk 6
      ⟨235, 236, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_7 :
    b4_00ababb_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_8 :
    b4_00ababb_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_9 :
    b4_00ababb_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_10 :
    b4_00ababb_odBoxOk 6
      ⟨239, 240, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_11 :
    b4_00ababb_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_12 :
    b4_00ababb_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_13 :
    b4_00ababb_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_14 :
    b4_00ababb_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_15 :
    b4_00ababb_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_16 :
    b4_00ababb_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_17 :
    b4_00ababb_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_18 :
    b4_00ababb_odBoxOk 6
      ⟨247, 248, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_19 :
    b4_00ababb_odBoxOk 6
      ⟨248, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_20 :
    b4_00ababb_odBoxOk 6
      ⟨249, 250, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_21 :
    b4_00ababb_odBoxOk 6
      ⟨250, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_22 :
    b4_00ababb_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_23 :
    b4_00ababb_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_24 :
    b4_00ababb_odBoxOk 6
      ⟨253, 254, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_25 :
    b4_00ababb_odBoxOk 6
      ⟨127, 128, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_26 :
    b4_00ababb_odBoxOk 6
      ⟨128, 129, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_27 :
    b4_00ababb_odBoxOk 6
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_28 :
    b4_00ababb_odBoxOk 6
      ⟨130, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_29 :
    b4_00ababb_odBoxOk 6
      ⟨131, 132, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_30 :
    b4_00ababb_odBoxOk 6
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_31 :
    b4_00ababb_odBoxOk 6
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_32 :
    b4_00ababb_odBoxOk 6
      ⟨134, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_33 :
    b4_00ababb_odBoxOk 6
      ⟨135, 136, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_34 :
    b4_00ababb_odBoxOk 6
      ⟨136, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_35 :
    b4_00ababb_odBoxOk 6
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_36 :
    b4_00ababb_odBoxOk 6
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_37 :
    b4_00ababb_odBoxOk 6
      ⟨139, 140, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_38 :
    b4_00ababb_odBoxOk 6
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_39 :
    b4_00ababb_odBoxOk 6
      ⟨141, 142, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_40 :
    b4_00ababb_odBoxOk 6
      ⟨142, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_41 :
    b4_00ababb_odBoxOk 6
      ⟨143, 144, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_42 :
    b4_00ababb_odBoxOk 6
      ⟨144, 145, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_43 :
    b4_00ababb_odBoxOk 6
      ⟨145, 147, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_44 :
    b4_00ababb_odBoxOk 6
      ⟨147, 149, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_45 :
    b4_00ababb_odBoxOk 6
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_46 :
    b4_00ababb_odBoxOk 6
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_47 :
    b4_00ababb_odBoxOk 6
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_48 :
    b4_00ababb_odBoxOk 6
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_49 :
    b4_00ababb_odBoxOk 6
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_50 :
    b4_00ababb_odBoxOk 6
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_51 :
    b4_00ababb_odBoxOk 6
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_52 :
    b4_00ababb_odBoxOk 6
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_53 :
    b4_00ababb_odBoxOk 6
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_54 :
    b4_00ababb_odBoxOk 6
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_55 :
    b4_00ababb_odBoxOk 6
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_56 :
    b4_00ababb_odBoxOk 6
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_57 :
    b4_00ababb_odBoxOk 6
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_58 :
    b4_00ababb_odBoxOk 6
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_59 :
    b4_00ababb_odBoxOk 6
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_60 :
    b4_00ababb_odBoxOk 6
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_61 :
    b4_00ababb_odBoxOk 6
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_62 :
    b4_00ababb_odBoxOk 6
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_63 :
    b4_00ababb_odBoxOk 6
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_64 :
    b4_00ababb_odBoxOk 6
      ⟨187, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_65 :
    b4_00ababb_odBoxOk 6
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_66 :
    b4_00ababb_odBoxOk 6
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_67 :
    b4_00ababb_odBoxOk 6
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_68 :
    b4_00ababb_odBoxOk 6
      ⟨195, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_69 :
    b4_00ababb_odBoxOk 6
      ⟨197, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_70 :
    b4_00ababb_odBoxOk 6
      ⟨199, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_71 :
    b4_00ababb_odBoxOk 6
      ⟨201, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_72 :
    b4_00ababb_odBoxOk 6
      ⟨203, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_73 :
    b4_00ababb_odBoxOk 6
      ⟨205, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_74 :
    b4_00ababb_odBoxOk 6
      ⟨207, 209, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_75 :
    b4_00ababb_odBoxOk 6
      ⟨209, 211, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_76 :
    b4_00ababb_odBoxOk 6
      ⟨211, 213, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_77 :
    b4_00ababb_odBoxOk 6
      ⟨213, 215, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_78 :
    b4_00ababb_odBoxOk 6
      ⟨215, 217, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_79 :
    b4_00ababb_odBoxOk 6
      ⟨217, 221, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_80 :
    b4_00ababb_odBoxOk 6
      ⟨221, 225, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_81 :
    b4_00ababb_odBoxOk 6
      ⟨225, 229, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_82 :
    b4_00ababb_odBoxOk 6
      ⟨229, 233, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_83 :
    b4_00ababb_odBoxOk 6
      ⟨233, 237, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_84 :
    b4_00ababb_odBoxOk 6
      ⟨237, 241, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_85 :
    b4_00ababb_odBoxOk 6
      ⟨241, 245, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_86 :
    b4_00ababb_odBoxOk 6
      ⟨245, 249, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_87 :
    b4_00ababb_odBoxOk 6
      ⟨249, 253, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_88 :
    b4_00ababb_odBoxOk 6
      ⟨253, 257, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_89 :
    b4_00ababb_odBoxOk 6
      ⟨257, 261, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_90 :
    b4_00ababb_odBoxOk 6
      ⟨261, 265, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_91 :
    b4_00ababb_odBoxOk 6
      ⟨265, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_92 :
    b4_00ababb_odBoxOk 6
      ⟨269, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_93 :
    b4_00ababb_odBoxOk 6
      ⟨273, 277, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_94 :
    b4_00ababb_odBoxOk 6
      ⟨277, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_95 :
    b4_00ababb_odBoxOk 6
      ⟨281, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_96 :
    b4_00ababb_odBoxOk 6
      ⟨285, 293, 16, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_97 :
    b4_00ababb_odBoxOk 6
      ⟨293, 301, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_98 :
    b4_00ababb_odBoxOk 6
      ⟨301, 309, 16, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_99 :
    b4_00ababb_odBoxOk 6
      ⟨309, 317, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_100 :
    b4_00ababb_odBoxOk 6
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_101 :
    b4_00ababb_odBoxOk 6
      ⟨325, 333, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_102 :
    b4_00ababb_odBoxOk 6
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_103 :
    b4_00ababb_odBoxOk 6
      ⟨341, 349, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_104 :
    b4_00ababb_odBoxOk 6
      ⟨349, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_105 :
    b4_00ababb_odBoxOk 6
      ⟨357, 365, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_106 :
    b4_00ababb_odBoxOk 6
      ⟨365, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_107 :
    b4_00ababb_odBoxOk 6
      ⟨373, 381, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_108 :
    b4_00ababb_odBoxOk 6
      ⟨381, 389, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_109 :
    b4_00ababb_odBoxOk 6
      ⟨389, 397, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_110 :
    b4_00ababb_odBoxOk 6
      ⟨397, 405, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_111 :
    b4_00ababb_odBoxOk 6
      ⟨405, 421, 16, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_112 :
    b4_00ababb_odBoxOk 6
      ⟨421, 437, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_113 :
    b4_00ababb_odBoxOk 6
      ⟨437, 453, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_114 :
    b4_00ababb_odBoxOk 6
      ⟨453, 469, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_115 :
    b4_00ababb_odBoxOk 6
      ⟨469, 485, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_116 :
    b4_00ababb_odBoxOk 6
      ⟨485, 501, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_117 :
    b4_00ababb_odBoxOk 6
      ⟨501, 517, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_118 :
    b4_00ababb_odBoxOk 6
      ⟨517, 533, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_119 :
    b4_00ababb_odBoxOk 6
      ⟨533, 549, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_120 :
    b4_00ababb_odBoxOk 6
      ⟨549, 565, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_121 :
    b4_00ababb_odBoxOk 6
      ⟨565, 581, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_122 :
    b4_00ababb_odBoxOk 6
      ⟨581, 597, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_123 :
    b4_00ababb_odBoxOk 6
      ⟨597, 613, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_124 :
    b4_00ababb_odBoxOk 6
      ⟨613, 629, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_125 :
    b4_00ababb_odBoxOk 6
      ⟨629, 661, 16, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_126 :
    b4_00ababb_odBoxOk 6
      ⟨661, 693, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_127 :
    b4_00ababb_odBoxOk 6
      ⟨693, 725, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_128 :
    b4_00ababb_odBoxOk 6
      ⟨1450, 1493, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_129 :
    b4_00ababb_odBoxOk 6
      ⟨1493, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 6
      48 1
      179 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 6
      48 1
      7 1 (b4_00ababb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_59 <|
  hr
private theorem b4_00ababb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 6
      48 1
      549 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 6
      48 1
      179 16 (b4_00ababb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_119 <|
  hr
private theorem b4_00ababb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 6
      48 1
      549 16 b4_00ababb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od6_129 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_00ababb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 6
      48 1
      7 1 b4_00ababb_od6_boxes = true :=
  b4_00ababb_od6_ok_s0 <|
  b4_00ababb_od6_ok_s1 <|
  b4_00ababb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
