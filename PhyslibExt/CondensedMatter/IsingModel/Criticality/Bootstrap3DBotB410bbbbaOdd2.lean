/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaCore

/-!
# Mixed Odd Chunk 2 for `[0.51805,0.5184]x[1.37375,1.374375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b4_10bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbba_od2_0 :
    b4_10bbbba_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_1 :
    b4_10bbbba_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_2 :
    b4_10bbbba_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_3 :
    b4_10bbbba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_4 :
    b4_10bbbba_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_5 :
    b4_10bbbba_odBoxOk 2
      ⟨108, 109, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_6 :
    b4_10bbbba_odBoxOk 2
      ⟨109, 110, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_7 :
    b4_10bbbba_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_8 :
    b4_10bbbba_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_9 :
    b4_10bbbba_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_10 :
    b4_10bbbba_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_11 :
    b4_10bbbba_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_12 :
    b4_10bbbba_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_13 :
    b4_10bbbba_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_14 :
    b4_10bbbba_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_15 :
    b4_10bbbba_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_16 :
    b4_10bbbba_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_17 :
    b4_10bbbba_odBoxOk 2
      ⟨232, 233, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_18 :
    b4_10bbbba_odBoxOk 2
      ⟨233, 234, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_19 :
    b4_10bbbba_odBoxOk 2
      ⟨234, 235, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_20 :
    b4_10bbbba_odBoxOk 2
      ⟨235, 236, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_21 :
    b4_10bbbba_odBoxOk 2
      ⟨236, 237, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_22 :
    b4_10bbbba_odBoxOk 2
      ⟨237, 238, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_23 :
    b4_10bbbba_odBoxOk 2
      ⟨238, 239, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_24 :
    b4_10bbbba_odBoxOk 2
      ⟨239, 240, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_25 :
    b4_10bbbba_odBoxOk 2
      ⟨240, 241, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_26 :
    b4_10bbbba_odBoxOk 2
      ⟨241, 242, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_27 :
    b4_10bbbba_odBoxOk 2
      ⟨242, 243, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_28 :
    b4_10bbbba_odBoxOk 2
      ⟨243, 244, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_29 :
    b4_10bbbba_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_30 :
    b4_10bbbba_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_31 :
    b4_10bbbba_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_32 :
    b4_10bbbba_odBoxOk 2
      ⟨247, 248, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_33 :
    b4_10bbbba_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_34 :
    b4_10bbbba_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_35 :
    b4_10bbbba_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_36 :
    b4_10bbbba_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_37 :
    b4_10bbbba_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_38 :
    b4_10bbbba_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_39 :
    b4_10bbbba_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_40 :
    b4_10bbbba_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_41 :
    b4_10bbbba_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_42 :
    b4_10bbbba_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_43 :
    b4_10bbbba_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_44 :
    b4_10bbbba_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_45 :
    b4_10bbbba_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_46 :
    b4_10bbbba_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_47 :
    b4_10bbbba_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_48 :
    b4_10bbbba_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_49 :
    b4_10bbbba_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_50 :
    b4_10bbbba_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_51 :
    b4_10bbbba_odBoxOk 2
      ⟨266, 267, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_52 :
    b4_10bbbba_odBoxOk 2
      ⟨267, 268, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_53 :
    b4_10bbbba_odBoxOk 2
      ⟨268, 269, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_54 :
    b4_10bbbba_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_55 :
    b4_10bbbba_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_56 :
    b4_10bbbba_odBoxOk 2
      ⟨271, 272, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_57 :
    b4_10bbbba_odBoxOk 2
      ⟨272, 273, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_58 :
    b4_10bbbba_odBoxOk 2
      ⟨273, 274, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_59 :
    b4_10bbbba_odBoxOk 2
      ⟨274, 275, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_60 :
    b4_10bbbba_odBoxOk 2
      ⟨275, 276, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_61 :
    b4_10bbbba_odBoxOk 2
      ⟨276, 277, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_62 :
    b4_10bbbba_odBoxOk 2
      ⟨277, 278, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_63 :
    b4_10bbbba_odBoxOk 2
      ⟨278, 279, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_64 :
    b4_10bbbba_odBoxOk 2
      ⟨279, 280, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_65 :
    b4_10bbbba_odBoxOk 2
      ⟨280, 281, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_66 :
    b4_10bbbba_odBoxOk 2
      ⟨281, 282, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_67 :
    b4_10bbbba_odBoxOk 2
      ⟨282, 283, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_68 :
    b4_10bbbba_odBoxOk 2
      ⟨283, 284, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_69 :
    b4_10bbbba_odBoxOk 2
      ⟨284, 285, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_70 :
    b4_10bbbba_odBoxOk 2
      ⟨285, 286, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_71 :
    b4_10bbbba_odBoxOk 2
      ⟨286, 287, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_72 :
    b4_10bbbba_odBoxOk 2
      ⟨287, 288, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_73 :
    b4_10bbbba_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_74 :
    b4_10bbbba_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_75 :
    b4_10bbbba_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_76 :
    b4_10bbbba_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_77 :
    b4_10bbbba_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_78 :
    b4_10bbbba_odBoxOk 2
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_79 :
    b4_10bbbba_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_80 :
    b4_10bbbba_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_81 :
    b4_10bbbba_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_82 :
    b4_10bbbba_odBoxOk 2
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_83 :
    b4_10bbbba_odBoxOk 2
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_84 :
    b4_10bbbba_odBoxOk 2
      ⟨299, 300, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_85 :
    b4_10bbbba_odBoxOk 2
      ⟨300, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_86 :
    b4_10bbbba_odBoxOk 2
      ⟨301, 302, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_87 :
    b4_10bbbba_odBoxOk 2
      ⟨151, 152, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_88 :
    b4_10bbbba_odBoxOk 2
      ⟨152, 153, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_89 :
    b4_10bbbba_odBoxOk 2
      ⟨153, 154, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_90 :
    b4_10bbbba_odBoxOk 2
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_91 :
    b4_10bbbba_odBoxOk 2
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_92 :
    b4_10bbbba_odBoxOk 2
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_93 :
    b4_10bbbba_odBoxOk 2
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_94 :
    b4_10bbbba_odBoxOk 2
      ⟨158, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_95 :
    b4_10bbbba_odBoxOk 2
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_96 :
    b4_10bbbba_odBoxOk 2
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_97 :
    b4_10bbbba_odBoxOk 2
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_98 :
    b4_10bbbba_odBoxOk 2
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_99 :
    b4_10bbbba_odBoxOk 2
      ⟨163, 164, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_100 :
    b4_10bbbba_odBoxOk 2
      ⟨164, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_101 :
    b4_10bbbba_odBoxOk 2
      ⟨165, 166, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_102 :
    b4_10bbbba_odBoxOk 2
      ⟨166, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_103 :
    b4_10bbbba_odBoxOk 2
      ⟨167, 168, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_104 :
    b4_10bbbba_odBoxOk 2
      ⟨168, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_105 :
    b4_10bbbba_odBoxOk 2
      ⟨169, 170, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_106 :
    b4_10bbbba_odBoxOk 2
      ⟨170, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_107 :
    b4_10bbbba_odBoxOk 2
      ⟨171, 172, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_108 :
    b4_10bbbba_odBoxOk 2
      ⟨86, 87, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_109 :
    b4_10bbbba_odBoxOk 2
      ⟨87, 88, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_110 :
    b4_10bbbba_odBoxOk 2
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_111 :
    b4_10bbbba_odBoxOk 2
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_112 :
    b4_10bbbba_odBoxOk 2
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_113 :
    b4_10bbbba_odBoxOk 2
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_114 :
    b4_10bbbba_odBoxOk 2
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_115 :
    b4_10bbbba_odBoxOk 2
      ⟨93, 94, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_116 :
    b4_10bbbba_odBoxOk 2
      ⟨94, 95, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_117 :
    b4_10bbbba_odBoxOk 2
      ⟨95, 96, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_118 :
    b4_10bbbba_odBoxOk 2
      ⟨96, 97, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_119 :
    b4_10bbbba_odBoxOk 2
      ⟨97, 98, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_120 :
    b4_10bbbba_odBoxOk 2
      ⟨98, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_121 :
    b4_10bbbba_odBoxOk 2
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_122 :
    b4_10bbbba_odBoxOk 2
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_123 :
    b4_10bbbba_odBoxOk 2
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_124 :
    b4_10bbbba_odBoxOk 2
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_125 :
    b4_10bbbba_odBoxOk 2
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_126 :
    b4_10bbbba_odBoxOk 2
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_127 :
    b4_10bbbba_odBoxOk 2
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_128 :
    b4_10bbbba_odBoxOk 2
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_129 :
    b4_10bbbba_odBoxOk 2
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_130 :
    b4_10bbbba_odBoxOk 2
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_131 :
    b4_10bbbba_odBoxOk 2
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_132 :
    b4_10bbbba_odBoxOk 2
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_133 :
    b4_10bbbba_odBoxOk 2
      ⟨111, 112, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_134 :
    b4_10bbbba_odBoxOk 2
      ⟨112, 113, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_135 :
    b4_10bbbba_odBoxOk 2
      ⟨113, 114, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_136 :
    b4_10bbbba_odBoxOk 2
      ⟨114, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_137 :
    b4_10bbbba_odBoxOk 2
      ⟨115, 116, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_138 :
    b4_10bbbba_odBoxOk 2
      ⟨116, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_139 :
    b4_10bbbba_odBoxOk 2
      ⟨117, 118, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_140 :
    b4_10bbbba_odBoxOk 2
      ⟨118, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_141 :
    b4_10bbbba_odBoxOk 2
      ⟨119, 120, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_142 :
    b4_10bbbba_odBoxOk 2
      ⟨120, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_143 :
    b4_10bbbba_odBoxOk 2
      ⟨121, 122, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_144 :
    b4_10bbbba_odBoxOk 2
      ⟨122, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_145 :
    b4_10bbbba_odBoxOk 2
      ⟨123, 124, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_146 :
    b4_10bbbba_odBoxOk 2
      ⟨124, 125, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_147 :
    b4_10bbbba_odBoxOk 2
      ⟨125, 126, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_148 :
    b4_10bbbba_odBoxOk 2
      ⟨126, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_149 :
    b4_10bbbba_odBoxOk 2
      ⟨127, 128, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_150 :
    b4_10bbbba_odBoxOk 2
      ⟨128, 129, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_151 :
    b4_10bbbba_odBoxOk 2
      ⟨129, 130, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_152 :
    b4_10bbbba_odBoxOk 2
      ⟨130, 131, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_153 :
    b4_10bbbba_odBoxOk 2
      ⟨131, 132, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_154 :
    b4_10bbbba_odBoxOk 2
      ⟨132, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_155 :
    b4_10bbbba_odBoxOk 2
      ⟨133, 134, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_156 :
    b4_10bbbba_odBoxOk 2
      ⟨134, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_157 :
    b4_10bbbba_odBoxOk 2
      ⟨135, 136, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_158 :
    b4_10bbbba_odBoxOk 2
      ⟨136, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_159 :
    b4_10bbbba_odBoxOk 2
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_160 :
    b4_10bbbba_odBoxOk 2
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_161 :
    b4_10bbbba_odBoxOk 2
      ⟨139, 140, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_162 :
    b4_10bbbba_odBoxOk 2
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_163 :
    b4_10bbbba_odBoxOk 2
      ⟨141, 142, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_164 :
    b4_10bbbba_odBoxOk 2
      ⟨142, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_165 :
    b4_10bbbba_odBoxOk 2
      ⟨143, 144, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_166 :
    b4_10bbbba_odBoxOk 2
      ⟨144, 145, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_167 :
    b4_10bbbba_odBoxOk 2
      ⟨145, 147, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_168 :
    b4_10bbbba_odBoxOk 2
      ⟨147, 149, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_169 :
    b4_10bbbba_odBoxOk 2
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_170 :
    b4_10bbbba_odBoxOk 2
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_171 :
    b4_10bbbba_odBoxOk 2
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_172 :
    b4_10bbbba_odBoxOk 2
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_173 :
    b4_10bbbba_odBoxOk 2
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_174 :
    b4_10bbbba_odBoxOk 2
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_175 :
    b4_10bbbba_odBoxOk 2
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_176 :
    b4_10bbbba_odBoxOk 2
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_177 :
    b4_10bbbba_odBoxOk 2
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_178 :
    b4_10bbbba_odBoxOk 2
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_179 :
    b4_10bbbba_odBoxOk 2
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_180 :
    b4_10bbbba_odBoxOk 2
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_181 :
    b4_10bbbba_odBoxOk 2
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_182 :
    b4_10bbbba_odBoxOk 2
      ⟨175, 177, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_183 :
    b4_10bbbba_odBoxOk 2
      ⟨177, 179, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_184 :
    b4_10bbbba_odBoxOk 2
      ⟨179, 181, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_185 :
    b4_10bbbba_odBoxOk 2
      ⟨181, 183, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_186 :
    b4_10bbbba_odBoxOk 2
      ⟨183, 185, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_187 :
    b4_10bbbba_odBoxOk 2
      ⟨185, 187, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_188 :
    b4_10bbbba_odBoxOk 2
      ⟨187, 191, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_189 :
    b4_10bbbba_odBoxOk 2
      ⟨191, 195, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_190 :
    b4_10bbbba_odBoxOk 2
      ⟨195, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_191 :
    b4_10bbbba_odBoxOk 2
      ⟨199, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_192 :
    b4_10bbbba_odBoxOk 2
      ⟨203, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_193 :
    b4_10bbbba_odBoxOk 2
      ⟨207, 211, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_194 :
    b4_10bbbba_odBoxOk 2
      ⟨211, 215, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_195 :
    b4_10bbbba_odBoxOk 2
      ⟨215, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_196 :
    b4_10bbbba_odBoxOk 2
      ⟨219, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_197 :
    b4_10bbbba_odBoxOk 2
      ⟨223, 227, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_198 :
    b4_10bbbba_odBoxOk 2
      ⟨227, 231, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_199 :
    b4_10bbbba_odBoxOk 2
      ⟨231, 235, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_200 :
    b4_10bbbba_odBoxOk 2
      ⟨235, 239, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_201 :
    b4_10bbbba_odBoxOk 2
      ⟨239, 243, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_202 :
    b4_10bbbba_odBoxOk 2
      ⟨243, 247, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_203 :
    b4_10bbbba_odBoxOk 2
      ⟨247, 251, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_204 :
    b4_10bbbba_odBoxOk 2
      ⟨251, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_205 :
    b4_10bbbba_odBoxOk 2
      ⟨255, 263, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_206 :
    b4_10bbbba_odBoxOk 2
      ⟨263, 271, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_207 :
    b4_10bbbba_odBoxOk 2
      ⟨271, 279, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_208 :
    b4_10bbbba_odBoxOk 2
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_209 :
    b4_10bbbba_odBoxOk 2
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_210 :
    b4_10bbbba_odBoxOk 2
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_211 :
    b4_10bbbba_odBoxOk 2
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_212 :
    b4_10bbbba_odBoxOk 2
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_213 :
    b4_10bbbba_odBoxOk 2
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_214 :
    b4_10bbbba_odBoxOk 2
      ⟨327, 335, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_215 :
    b4_10bbbba_odBoxOk 2
      ⟨335, 343, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_216 :
    b4_10bbbba_odBoxOk 2
      ⟨343, 351, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_217 :
    b4_10bbbba_odBoxOk 2
      ⟨351, 359, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_218 :
    b4_10bbbba_odBoxOk 2
      ⟨359, 367, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_219 :
    b4_10bbbba_odBoxOk 2
      ⟨367, 375, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_220 :
    b4_10bbbba_odBoxOk 2
      ⟨375, 391, 16, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_221 :
    b4_10bbbba_odBoxOk 2
      ⟨391, 407, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_222 :
    b4_10bbbba_odBoxOk 2
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_223 :
    b4_10bbbba_odBoxOk 2
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_224 :
    b4_10bbbba_odBoxOk 2
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_225 :
    b4_10bbbba_odBoxOk 2
      ⟨455, 471, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_226 :
    b4_10bbbba_odBoxOk 2
      ⟨471, 487, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_227 :
    b4_10bbbba_odBoxOk 2
      ⟨487, 503, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_228 :
    b4_10bbbba_odBoxOk 2
      ⟨503, 519, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_229 :
    b4_10bbbba_odBoxOk 2
      ⟨519, 535, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_230 :
    b4_10bbbba_odBoxOk 2
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_231 :
    b4_10bbbba_odBoxOk 2
      ⟨551, 567, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_232 :
    b4_10bbbba_odBoxOk 2
      ⟨567, 583, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_233 :
    b4_10bbbba_odBoxOk 2
      ⟨583, 599, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_234 :
    b4_10bbbba_odBoxOk 2
      ⟨599, 615, 16, 11, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_235 :
    b4_10bbbba_odBoxOk 2
      ⟨615, 647, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_236 :
    b4_10bbbba_odBoxOk 2
      ⟨647, 679, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_237 :
    b4_10bbbba_odBoxOk 2
      ⟨679, 711, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_238 :
    b4_10bbbba_odBoxOk 2
      ⟨1422, 1479, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_239 :
    b4_10bbbba_odBoxOk 2
      ⟨1479, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 2
      48 1
      275 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 2
      48 1
      3 1 (b4_10bbbba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_59 <|
  hr
private theorem b4_10bbbba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 2
      48 1
      98 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 2
      48 1
      275 64 (b4_10bbbba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_119 <|
  hr
private theorem b4_10bbbba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 2
      48 1
      171 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 2
      48 1
      98 16 (b4_10bbbba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_179 <|
  hr
private theorem b4_10bbbba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 2
      48 1
      171 16 b4_10bbbba_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od2_239 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10bbbba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 2
      48 1
      3 1 b4_10bbbba_od2_boxes = true :=
  b4_10bbbba_od2_ok_s0 <|
  b4_10bbbba_od2_ok_s1 <|
  b4_10bbbba_od2_ok_s2 <|
  b4_10bbbba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
