/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A08baCore

/-!
# Mixed Even Chunk 3 for `[0.517,0.5184]x[1.251,1.2525]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b3a_08ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_08ba_ev6_0 :
    b3a_08ba_evBoxOk 6 ⟨448, 449, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_1 :
    b3a_08ba_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_2 :
    b3a_08ba_evBoxOk 6 ⟨225, 226, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_3 :
    b3a_08ba_evBoxOk 6 ⟨226, 227, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_4 :
    b3a_08ba_evBoxOk 6 ⟨227, 228, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_5 :
    b3a_08ba_evBoxOk 6 ⟨228, 229, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_6 :
    b3a_08ba_evBoxOk 6 ⟨229, 230, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_7 :
    b3a_08ba_evBoxOk 6 ⟨230, 231, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_8 :
    b3a_08ba_evBoxOk 6 ⟨231, 232, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_9 :
    b3a_08ba_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_10 :
    b3a_08ba_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_11 :
    b3a_08ba_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_12 :
    b3a_08ba_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_13 :
    b3a_08ba_evBoxOk 6 ⟨236, 237, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_14 :
    b3a_08ba_evBoxOk 6 ⟨237, 238, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_15 :
    b3a_08ba_evBoxOk 6 ⟨238, 239, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_16 :
    b3a_08ba_evBoxOk 6 ⟨239, 240, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_17 :
    b3a_08ba_evBoxOk 6 ⟨240, 241, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_18 :
    b3a_08ba_evBoxOk 6 ⟨241, 242, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_19 :
    b3a_08ba_evBoxOk 6 ⟨242, 243, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_20 :
    b3a_08ba_evBoxOk 6 ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_21 :
    b3a_08ba_evBoxOk 6 ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_22 :
    b3a_08ba_evBoxOk 6 ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_23 :
    b3a_08ba_evBoxOk 6 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_24 :
    b3a_08ba_evBoxOk 6 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_25 :
    b3a_08ba_evBoxOk 6 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_26 :
    b3a_08ba_evBoxOk 6 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_27 :
    b3a_08ba_evBoxOk 6 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_28 :
    b3a_08ba_evBoxOk 6 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_29 :
    b3a_08ba_evBoxOk 6 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_30 :
    b3a_08ba_evBoxOk 6 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_31 :
    b3a_08ba_evBoxOk 6 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_32 :
    b3a_08ba_evBoxOk 6 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_33 :
    b3a_08ba_evBoxOk 6 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_34 :
    b3a_08ba_evBoxOk 6 ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_35 :
    b3a_08ba_evBoxOk 6 ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_36 :
    b3a_08ba_evBoxOk 6 ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_37 :
    b3a_08ba_evBoxOk 6 ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_38 :
    b3a_08ba_evBoxOk 6 ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_39 :
    b3a_08ba_evBoxOk 6 ⟨262, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_40 :
    b3a_08ba_evBoxOk 6 ⟨263, 264, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_41 :
    b3a_08ba_evBoxOk 6 ⟨264, 265, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_42 :
    b3a_08ba_evBoxOk 6 ⟨265, 266, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_43 :
    b3a_08ba_evBoxOk 6 ⟨266, 267, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_44 :
    b3a_08ba_evBoxOk 6 ⟨267, 268, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_45 :
    b3a_08ba_evBoxOk 6 ⟨268, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_46 :
    b3a_08ba_evBoxOk 6 ⟨269, 270, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_47 :
    b3a_08ba_evBoxOk 6 ⟨270, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_48 :
    b3a_08ba_evBoxOk 6 ⟨271, 272, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_49 :
    b3a_08ba_evBoxOk 6 ⟨272, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_50 :
    b3a_08ba_evBoxOk 6 ⟨273, 274, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_51 :
    b3a_08ba_evBoxOk 6 ⟨274, 275, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_52 :
    b3a_08ba_evBoxOk 6 ⟨275, 276, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_53 :
    b3a_08ba_evBoxOk 6 ⟨276, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_54 :
    b3a_08ba_evBoxOk 6 ⟨277, 278, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_55 :
    b3a_08ba_evBoxOk 6 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_56 :
    b3a_08ba_evBoxOk 6 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_57 :
    b3a_08ba_evBoxOk 6 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_58 :
    b3a_08ba_evBoxOk 6 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_59 :
    b3a_08ba_evBoxOk 6 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_60 :
    b3a_08ba_evBoxOk 6 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_61 :
    b3a_08ba_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_62 :
    b3a_08ba_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_63 :
    b3a_08ba_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_64 :
    b3a_08ba_evBoxOk 6 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_65 :
    b3a_08ba_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_66 :
    b3a_08ba_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_67 :
    b3a_08ba_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_68 :
    b3a_08ba_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_69 :
    b3a_08ba_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_70 :
    b3a_08ba_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_71 :
    b3a_08ba_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_72 :
    b3a_08ba_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_73 :
    b3a_08ba_evBoxOk 6 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_74 :
    b3a_08ba_evBoxOk 6 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_75 :
    b3a_08ba_evBoxOk 6 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_76 :
    b3a_08ba_evBoxOk 6 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_77 :
    b3a_08ba_evBoxOk 6 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_78 :
    b3a_08ba_evBoxOk 6 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_79 :
    b3a_08ba_evBoxOk 6 ⟨302, 303, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_80 :
    b3a_08ba_evBoxOk 6 ⟨303, 304, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_81 :
    b3a_08ba_evBoxOk 6 ⟨304, 305, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_82 :
    b3a_08ba_evBoxOk 6 ⟨305, 306, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_83 :
    b3a_08ba_evBoxOk 6 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_84 :
    b3a_08ba_evBoxOk 6 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_85 :
    b3a_08ba_evBoxOk 6 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_86 :
    b3a_08ba_evBoxOk 6 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_87 :
    b3a_08ba_evBoxOk 6 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_88 :
    b3a_08ba_evBoxOk 6 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_89 :
    b3a_08ba_evBoxOk 6 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_90 :
    b3a_08ba_evBoxOk 6 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_91 :
    b3a_08ba_evBoxOk 6 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_92 :
    b3a_08ba_evBoxOk 6 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_93 :
    b3a_08ba_evBoxOk 6 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_94 :
    b3a_08ba_evBoxOk 6 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_95 :
    b3a_08ba_evBoxOk 6 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_96 :
    b3a_08ba_evBoxOk 6 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_97 :
    b3a_08ba_evBoxOk 6 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_98 :
    b3a_08ba_evBoxOk 6 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_99 :
    b3a_08ba_evBoxOk 6 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_100 :
    b3a_08ba_evBoxOk 6 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_101 :
    b3a_08ba_evBoxOk 6 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_102 :
    b3a_08ba_evBoxOk 6 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_103 :
    b3a_08ba_evBoxOk 6 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_104 :
    b3a_08ba_evBoxOk 6 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_105 :
    b3a_08ba_evBoxOk 6 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_106 :
    b3a_08ba_evBoxOk 6 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_107 :
    b3a_08ba_evBoxOk 6 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_108 :
    b3a_08ba_evBoxOk 6 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_109 :
    b3a_08ba_evBoxOk 6 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_110 :
    b3a_08ba_evBoxOk 6 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_111 :
    b3a_08ba_evBoxOk 6 ⟨167, 168, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_112 :
    b3a_08ba_evBoxOk 6 ⟨168, 169, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_113 :
    b3a_08ba_evBoxOk 6 ⟨169, 170, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_114 :
    b3a_08ba_evBoxOk 6 ⟨170, 171, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_115 :
    b3a_08ba_evBoxOk 6 ⟨171, 172, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_116 :
    b3a_08ba_evBoxOk 6 ⟨172, 173, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_117 :
    b3a_08ba_evBoxOk 6 ⟨173, 174, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_118 :
    b3a_08ba_evBoxOk 6 ⟨174, 175, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_119 :
    b3a_08ba_evBoxOk 6 ⟨175, 176, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_120 :
    b3a_08ba_evBoxOk 6 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_121 :
    b3a_08ba_evBoxOk 6 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_122 :
    b3a_08ba_evBoxOk 6 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_123 :
    b3a_08ba_evBoxOk 6 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_124 :
    b3a_08ba_evBoxOk 6 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_125 :
    b3a_08ba_evBoxOk 6 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_126 :
    b3a_08ba_evBoxOk 6 ⟨91, 92, 8, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_127 :
    b3a_08ba_evBoxOk 6 ⟨92, 93, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_128 :
    b3a_08ba_evBoxOk 6 ⟨93, 94, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_129 :
    b3a_08ba_evBoxOk 6 ⟨94, 95, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_130 :
    b3a_08ba_evBoxOk 6 ⟨95, 96, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_131 :
    b3a_08ba_evBoxOk 6 ⟨96, 97, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_132 :
    b3a_08ba_evBoxOk 6 ⟨97, 98, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_133 :
    b3a_08ba_evBoxOk 6 ⟨98, 99, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_134 :
    b3a_08ba_evBoxOk 6 ⟨99, 100, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_135 :
    b3a_08ba_evBoxOk 6 ⟨100, 101, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_136 :
    b3a_08ba_evBoxOk 6 ⟨101, 102, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_137 :
    b3a_08ba_evBoxOk 6 ⟨102, 103, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_138 :
    b3a_08ba_evBoxOk 6 ⟨103, 104, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_139 :
    b3a_08ba_evBoxOk 6 ⟨52, 53, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_140 :
    b3a_08ba_evBoxOk 6 ⟨53, 54, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_141 :
    b3a_08ba_evBoxOk 6 ⟨54, 55, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_142 :
    b3a_08ba_evBoxOk 6 ⟨55, 56, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_143 :
    b3a_08ba_evBoxOk 6 ⟨56, 57, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_144 :
    b3a_08ba_evBoxOk 6 ⟨57, 58, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_145 :
    b3a_08ba_evBoxOk 6 ⟨58, 59, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_146 :
    b3a_08ba_evBoxOk 6 ⟨59, 60, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_147 :
    b3a_08ba_evBoxOk 6 ⟨60, 61, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_148 :
    b3a_08ba_evBoxOk 6 ⟨61, 62, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_149 :
    b3a_08ba_evBoxOk 6 ⟨62, 63, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_150 :
    b3a_08ba_evBoxOk 6 ⟨63, 64, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_151 :
    b3a_08ba_evBoxOk 6 ⟨64, 65, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_152 :
    b3a_08ba_evBoxOk 6 ⟨65, 67, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_153 :
    b3a_08ba_evBoxOk 6 ⟨67, 69, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_154 :
    b3a_08ba_evBoxOk 6 ⟨69, 71, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_155 :
    b3a_08ba_evBoxOk 6 ⟨71, 73, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_156 :
    b3a_08ba_evBoxOk 6 ⟨73, 75, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_157 :
    b3a_08ba_evBoxOk 6 ⟨75, 77, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_158 :
    b3a_08ba_evBoxOk 6 ⟨77, 79, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_159 :
    b3a_08ba_evBoxOk 6 ⟨79, 81, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_160 :
    b3a_08ba_evBoxOk 6 ⟨81, 83, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_161 :
    b3a_08ba_evBoxOk 6 ⟨83, 85, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_162 :
    b3a_08ba_evBoxOk 6 ⟨85, 87, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_163 :
    b3a_08ba_evBoxOk 6 ⟨87, 89, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_164 :
    b3a_08ba_evBoxOk 6 ⟨89, 91, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_165 :
    b3a_08ba_evBoxOk 6 ⟨91, 93, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_166 :
    b3a_08ba_evBoxOk 6 ⟨93, 97, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_167 :
    b3a_08ba_evBoxOk 6 ⟨97, 101, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_168 :
    b3a_08ba_evBoxOk 6 ⟨101, 105, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_169 :
    b3a_08ba_evBoxOk 6 ⟨105, 109, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_170 :
    b3a_08ba_evBoxOk 6 ⟨109, 113, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_171 :
    b3a_08ba_evBoxOk 6 ⟨113, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_172 :
    b3a_08ba_evBoxOk 6 ⟨117, 121, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_173 :
    b3a_08ba_evBoxOk 6 ⟨121, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_174 :
    b3a_08ba_evBoxOk 6 ⟨125, 129, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_175 :
    b3a_08ba_evBoxOk 6 ⟨129, 133, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_176 :
    b3a_08ba_evBoxOk 6 ⟨133, 137, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_177 :
    b3a_08ba_evBoxOk 6 ⟨137, 141, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_178 :
    b3a_08ba_evBoxOk 6 ⟨141, 145, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_179 :
    b3a_08ba_evBoxOk 6 ⟨145, 149, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_180 :
    b3a_08ba_evBoxOk 6 ⟨149, 153, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_181 :
    b3a_08ba_evBoxOk 6 ⟨153, 157, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_182 :
    b3a_08ba_evBoxOk 6 ⟨157, 165, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_183 :
    b3a_08ba_evBoxOk 6 ⟨165, 173, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_184 :
    b3a_08ba_evBoxOk 6 ⟨173, 181, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_185 :
    b3a_08ba_evBoxOk 6 ⟨362, 373, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_186 :
    b3a_08ba_evBoxOk 6 ⟨373, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_08ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ba_m11 b3a_08ba_m12 b3a_08ba_m22
      b3a_08ba_m11Col b3a_08ba_m12Col b3a_08ba_m22Col
      b3a_08ba_hsI b3a_08ba_hσI b3a_08ba_heI
      6 48 1
      283 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ba_m11 b3a_08ba_m12 b3a_08ba_m22
      b3a_08ba_m11Col b3a_08ba_m12Col b3a_08ba_m22Col
      b3a_08ba_hsI b3a_08ba_hσI b3a_08ba_heI
      6 48 1
      7 1 (b3a_08ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_59 <|
  hr
private theorem b3a_08ba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ba_m11 b3a_08ba_m12 b3a_08ba_m22
      b3a_08ba_m11Col b3a_08ba_m12Col b3a_08ba_m22Col
      b3a_08ba_hsI b3a_08ba_hσI b3a_08ba_heI
      6 48 1
      176 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ba_m11 b3a_08ba_m12 b3a_08ba_m22
      b3a_08ba_m11Col b3a_08ba_m12Col b3a_08ba_m22Col
      b3a_08ba_hsI b3a_08ba_hσI b3a_08ba_heI
      6 48 1
      283 32 (b3a_08ba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_119 <|
  hr
private theorem b3a_08ba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ba_m11 b3a_08ba_m12 b3a_08ba_m22
      b3a_08ba_m11Col b3a_08ba_m12Col b3a_08ba_m22Col
      b3a_08ba_hsI b3a_08ba_hσI b3a_08ba_heI
      6 48 1
      149 4 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ba_m11 b3a_08ba_m12 b3a_08ba_m22
      b3a_08ba_m11Col b3a_08ba_m12Col b3a_08ba_m22Col
      b3a_08ba_hsI b3a_08ba_hσI b3a_08ba_heI
      6 48 1
      176 16 (b3a_08ba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_179 <|
  hr
private theorem b3a_08ba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ba_m11 b3a_08ba_m12 b3a_08ba_m22
      b3a_08ba_m11Col b3a_08ba_m12Col b3a_08ba_m22Col
      b3a_08ba_hsI b3a_08ba_hσI b3a_08ba_heI
      6 48 1
      149 4 b3a_08ba_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_08ba_ev6_186 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b3a_08ba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ba_m11 b3a_08ba_m12 b3a_08ba_m22
      b3a_08ba_m11Col b3a_08ba_m12Col b3a_08ba_m22Col
      b3a_08ba_hsI b3a_08ba_hσI b3a_08ba_heI
      6 48 1
      7 1 b3a_08ba_ev6_boxes = true :=
  b3a_08ba_ev6_ok_s0 <|
  b3a_08ba_ev6_ok_s1 <|
  b3a_08ba_ev6_ok_s2 <|
  b3a_08ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
