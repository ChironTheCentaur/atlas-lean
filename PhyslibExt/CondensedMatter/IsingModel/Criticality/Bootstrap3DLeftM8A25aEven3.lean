/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A25aCore

/-!
# Mixed Even Chunk 3 for `[0.516,0.517]x[1.245,1.2475]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m8a_25a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_25a_ev6_0 :
    m8a_25a_evBoxOk 6 ⟨448, 449, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_1 :
    m8a_25a_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_2 :
    m8a_25a_evBoxOk 6 ⟨225, 226, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_3 :
    m8a_25a_evBoxOk 6 ⟨226, 227, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_4 :
    m8a_25a_evBoxOk 6 ⟨227, 228, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_5 :
    m8a_25a_evBoxOk 6 ⟨228, 229, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_6 :
    m8a_25a_evBoxOk 6 ⟨229, 230, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_7 :
    m8a_25a_evBoxOk 6 ⟨230, 231, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_8 :
    m8a_25a_evBoxOk 6 ⟨231, 232, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_9 :
    m8a_25a_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_10 :
    m8a_25a_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_11 :
    m8a_25a_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_12 :
    m8a_25a_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_13 :
    m8a_25a_evBoxOk 6 ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_14 :
    m8a_25a_evBoxOk 6 ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_15 :
    m8a_25a_evBoxOk 6 ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_16 :
    m8a_25a_evBoxOk 6 ⟨239, 240, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_17 :
    m8a_25a_evBoxOk 6 ⟨240, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_18 :
    m8a_25a_evBoxOk 6 ⟨241, 242, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_19 :
    m8a_25a_evBoxOk 6 ⟨242, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_20 :
    m8a_25a_evBoxOk 6 ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_21 :
    m8a_25a_evBoxOk 6 ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_22 :
    m8a_25a_evBoxOk 6 ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_23 :
    m8a_25a_evBoxOk 6 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_24 :
    m8a_25a_evBoxOk 6 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_25 :
    m8a_25a_evBoxOk 6 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_26 :
    m8a_25a_evBoxOk 6 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_27 :
    m8a_25a_evBoxOk 6 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_28 :
    m8a_25a_evBoxOk 6 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_29 :
    m8a_25a_evBoxOk 6 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_30 :
    m8a_25a_evBoxOk 6 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_31 :
    m8a_25a_evBoxOk 6 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_32 :
    m8a_25a_evBoxOk 6 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_33 :
    m8a_25a_evBoxOk 6 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_34 :
    m8a_25a_evBoxOk 6 ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_35 :
    m8a_25a_evBoxOk 6 ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_36 :
    m8a_25a_evBoxOk 6 ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_37 :
    m8a_25a_evBoxOk 6 ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_38 :
    m8a_25a_evBoxOk 6 ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_39 :
    m8a_25a_evBoxOk 6 ⟨262, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_40 :
    m8a_25a_evBoxOk 6 ⟨263, 264, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_41 :
    m8a_25a_evBoxOk 6 ⟨264, 265, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_42 :
    m8a_25a_evBoxOk 6 ⟨265, 266, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_43 :
    m8a_25a_evBoxOk 6 ⟨266, 267, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_44 :
    m8a_25a_evBoxOk 6 ⟨267, 268, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_45 :
    m8a_25a_evBoxOk 6 ⟨268, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_46 :
    m8a_25a_evBoxOk 6 ⟨269, 270, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_47 :
    m8a_25a_evBoxOk 6 ⟨270, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_48 :
    m8a_25a_evBoxOk 6 ⟨271, 272, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_49 :
    m8a_25a_evBoxOk 6 ⟨272, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_50 :
    m8a_25a_evBoxOk 6 ⟨273, 274, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_51 :
    m8a_25a_evBoxOk 6 ⟨274, 275, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_52 :
    m8a_25a_evBoxOk 6 ⟨275, 276, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_53 :
    m8a_25a_evBoxOk 6 ⟨276, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_54 :
    m8a_25a_evBoxOk 6 ⟨277, 278, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_55 :
    m8a_25a_evBoxOk 6 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_56 :
    m8a_25a_evBoxOk 6 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_57 :
    m8a_25a_evBoxOk 6 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_58 :
    m8a_25a_evBoxOk 6 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_59 :
    m8a_25a_evBoxOk 6 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_60 :
    m8a_25a_evBoxOk 6 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_61 :
    m8a_25a_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_62 :
    m8a_25a_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_63 :
    m8a_25a_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_64 :
    m8a_25a_evBoxOk 6 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_65 :
    m8a_25a_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_66 :
    m8a_25a_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_67 :
    m8a_25a_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_68 :
    m8a_25a_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_69 :
    m8a_25a_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_70 :
    m8a_25a_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_71 :
    m8a_25a_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_72 :
    m8a_25a_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_73 :
    m8a_25a_evBoxOk 6 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_74 :
    m8a_25a_evBoxOk 6 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_75 :
    m8a_25a_evBoxOk 6 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_76 :
    m8a_25a_evBoxOk 6 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_77 :
    m8a_25a_evBoxOk 6 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_78 :
    m8a_25a_evBoxOk 6 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_79 :
    m8a_25a_evBoxOk 6 ⟨302, 303, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_80 :
    m8a_25a_evBoxOk 6 ⟨303, 304, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_81 :
    m8a_25a_evBoxOk 6 ⟨304, 305, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_82 :
    m8a_25a_evBoxOk 6 ⟨305, 306, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_83 :
    m8a_25a_evBoxOk 6 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_84 :
    m8a_25a_evBoxOk 6 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_85 :
    m8a_25a_evBoxOk 6 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_86 :
    m8a_25a_evBoxOk 6 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_87 :
    m8a_25a_evBoxOk 6 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_88 :
    m8a_25a_evBoxOk 6 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_89 :
    m8a_25a_evBoxOk 6 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_90 :
    m8a_25a_evBoxOk 6 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_91 :
    m8a_25a_evBoxOk 6 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_92 :
    m8a_25a_evBoxOk 6 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_93 :
    m8a_25a_evBoxOk 6 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_94 :
    m8a_25a_evBoxOk 6 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_95 :
    m8a_25a_evBoxOk 6 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_96 :
    m8a_25a_evBoxOk 6 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_97 :
    m8a_25a_evBoxOk 6 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_98 :
    m8a_25a_evBoxOk 6 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_99 :
    m8a_25a_evBoxOk 6 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_100 :
    m8a_25a_evBoxOk 6 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_101 :
    m8a_25a_evBoxOk 6 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_102 :
    m8a_25a_evBoxOk 6 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_103 :
    m8a_25a_evBoxOk 6 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_104 :
    m8a_25a_evBoxOk 6 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_105 :
    m8a_25a_evBoxOk 6 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_106 :
    m8a_25a_evBoxOk 6 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_107 :
    m8a_25a_evBoxOk 6 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_108 :
    m8a_25a_evBoxOk 6 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_109 :
    m8a_25a_evBoxOk 6 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_110 :
    m8a_25a_evBoxOk 6 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_111 :
    m8a_25a_evBoxOk 6 ⟨334, 335, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_112 :
    m8a_25a_evBoxOk 6 ⟨335, 336, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_113 :
    m8a_25a_evBoxOk 6 ⟨168, 169, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_114 :
    m8a_25a_evBoxOk 6 ⟨169, 170, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_115 :
    m8a_25a_evBoxOk 6 ⟨170, 171, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_116 :
    m8a_25a_evBoxOk 6 ⟨171, 172, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_117 :
    m8a_25a_evBoxOk 6 ⟨172, 173, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_118 :
    m8a_25a_evBoxOk 6 ⟨173, 174, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_119 :
    m8a_25a_evBoxOk 6 ⟨174, 175, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_120 :
    m8a_25a_evBoxOk 6 ⟨175, 176, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_121 :
    m8a_25a_evBoxOk 6 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_122 :
    m8a_25a_evBoxOk 6 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_123 :
    m8a_25a_evBoxOk 6 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_124 :
    m8a_25a_evBoxOk 6 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_125 :
    m8a_25a_evBoxOk 6 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_126 :
    m8a_25a_evBoxOk 6 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_127 :
    m8a_25a_evBoxOk 6 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_128 :
    m8a_25a_evBoxOk 6 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_129 :
    m8a_25a_evBoxOk 6 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_130 :
    m8a_25a_evBoxOk 6 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_131 :
    m8a_25a_evBoxOk 6 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_132 :
    m8a_25a_evBoxOk 6 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_133 :
    m8a_25a_evBoxOk 6 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_134 :
    m8a_25a_evBoxOk 6 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_135 :
    m8a_25a_evBoxOk 6 ⟨95, 96, 8, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_136 :
    m8a_25a_evBoxOk 6 ⟨96, 97, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_137 :
    m8a_25a_evBoxOk 6 ⟨97, 98, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_138 :
    m8a_25a_evBoxOk 6 ⟨98, 99, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_139 :
    m8a_25a_evBoxOk 6 ⟨99, 100, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_140 :
    m8a_25a_evBoxOk 6 ⟨100, 101, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_141 :
    m8a_25a_evBoxOk 6 ⟨101, 102, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_142 :
    m8a_25a_evBoxOk 6 ⟨102, 103, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_143 :
    m8a_25a_evBoxOk 6 ⟨103, 104, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_144 :
    m8a_25a_evBoxOk 6 ⟨104, 105, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_145 :
    m8a_25a_evBoxOk 6 ⟨105, 106, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_146 :
    m8a_25a_evBoxOk 6 ⟨106, 107, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_147 :
    m8a_25a_evBoxOk 6 ⟨107, 108, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_148 :
    m8a_25a_evBoxOk 6 ⟨108, 109, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_149 :
    m8a_25a_evBoxOk 6 ⟨109, 110, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_150 :
    m8a_25a_evBoxOk 6 ⟨110, 111, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_151 :
    m8a_25a_evBoxOk 6 ⟨111, 112, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_152 :
    m8a_25a_evBoxOk 6 ⟨112, 113, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_153 :
    m8a_25a_evBoxOk 6 ⟨113, 115, 8, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_154 :
    m8a_25a_evBoxOk 6 ⟨115, 117, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_155 :
    m8a_25a_evBoxOk 6 ⟨117, 119, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_156 :
    m8a_25a_evBoxOk 6 ⟨119, 121, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_157 :
    m8a_25a_evBoxOk 6 ⟨121, 123, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_158 :
    m8a_25a_evBoxOk 6 ⟨123, 125, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_159 :
    m8a_25a_evBoxOk 6 ⟨125, 127, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_160 :
    m8a_25a_evBoxOk 6 ⟨127, 129, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_161 :
    m8a_25a_evBoxOk 6 ⟨129, 131, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_162 :
    m8a_25a_evBoxOk 6 ⟨131, 133, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_163 :
    m8a_25a_evBoxOk 6 ⟨133, 135, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_164 :
    m8a_25a_evBoxOk 6 ⟨135, 137, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_165 :
    m8a_25a_evBoxOk 6 ⟨137, 139, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_166 :
    m8a_25a_evBoxOk 6 ⟨139, 141, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_167 :
    m8a_25a_evBoxOk 6 ⟨141, 143, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_168 :
    m8a_25a_evBoxOk 6 ⟨143, 145, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_169 :
    m8a_25a_evBoxOk 6 ⟨145, 147, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_170 :
    m8a_25a_evBoxOk 6 ⟨147, 151, 8, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_171 :
    m8a_25a_evBoxOk 6 ⟨151, 155, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_172 :
    m8a_25a_evBoxOk 6 ⟨155, 159, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_173 :
    m8a_25a_evBoxOk 6 ⟨159, 163, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_174 :
    m8a_25a_evBoxOk 6 ⟨163, 167, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_175 :
    m8a_25a_evBoxOk 6 ⟨167, 171, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_176 :
    m8a_25a_evBoxOk 6 ⟨171, 175, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_177 :
    m8a_25a_evBoxOk 6 ⟨175, 179, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_178 :
    m8a_25a_evBoxOk 6 ⟨179, 183, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_179 :
    m8a_25a_evBoxOk 6 ⟨183, 187, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_180 :
    m8a_25a_evBoxOk 6 ⟨187, 191, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_181 :
    m8a_25a_evBoxOk 6 ⟨191, 195, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_182 :
    m8a_25a_evBoxOk 6 ⟨195, 199, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_183 :
    m8a_25a_evBoxOk 6 ⟨199, 203, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_184 :
    m8a_25a_evBoxOk 6 ⟨203, 207, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_185 :
    m8a_25a_evBoxOk 6 ⟨207, 211, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_186 :
    m8a_25a_evBoxOk 6 ⟨211, 215, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_187 :
    m8a_25a_evBoxOk 6 ⟨215, 219, 8, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_188 :
    m8a_25a_evBoxOk 6 ⟨219, 227, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_189 :
    m8a_25a_evBoxOk 6 ⟨227, 235, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_190 :
    m8a_25a_evBoxOk 6 ⟨235, 243, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_191 :
    m8a_25a_evBoxOk 6 ⟨243, 251, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_192 :
    m8a_25a_evBoxOk 6 ⟨251, 259, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_193 :
    m8a_25a_evBoxOk 6 ⟨259, 267, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_194 :
    m8a_25a_evBoxOk 6 ⟨267, 275, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_195 :
    m8a_25a_evBoxOk 6 ⟨275, 283, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_196 :
    m8a_25a_evBoxOk 6 ⟨283, 291, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_197 :
    m8a_25a_evBoxOk 6 ⟨291, 299, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_198 :
    m8a_25a_evBoxOk 6 ⟨299, 307, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_199 :
    m8a_25a_evBoxOk 6 ⟨307, 315, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_200 :
    m8a_25a_evBoxOk 6 ⟨315, 323, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_201 :
    m8a_25a_evBoxOk 6 ⟨323, 331, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_202 :
    m8a_25a_evBoxOk 6 ⟨331, 339, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_203 :
    m8a_25a_evBoxOk 6 ⟨339, 347, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_204 :
    m8a_25a_evBoxOk 6 ⟨347, 355, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_205 :
    m8a_25a_evBoxOk 6 ⟨355, 363, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_206 :
    m8a_25a_evBoxOk 6 ⟨363, 371, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_207 :
    m8a_25a_evBoxOk 6 ⟨371, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_25a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_25a_m11 m8a_25a_m12 m8a_25a_m22
      m8a_25a_m11Col m8a_25a_m12Col m8a_25a_m22Col
      m8a_25a_hsI m8a_25a_hσI m8a_25a_heI
      6 48 1
      283 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_25a_m11 m8a_25a_m12 m8a_25a_m22
      m8a_25a_m11Col m8a_25a_m12Col m8a_25a_m22Col
      m8a_25a_hsI m8a_25a_hσI m8a_25a_heI
      6 48 1
      7 1 (m8a_25a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_59 <|
  hr
private theorem m8a_25a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_25a_m11 m8a_25a_m12 m8a_25a_m22
      m8a_25a_m11Col m8a_25a_m12Col m8a_25a_m22Col
      m8a_25a_hsI m8a_25a_hσI m8a_25a_heI
      6 48 1
      175 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_25a_m11 m8a_25a_m12 m8a_25a_m22
      m8a_25a_m11Col m8a_25a_m12Col m8a_25a_m22Col
      m8a_25a_hsI m8a_25a_hσI m8a_25a_heI
      6 48 1
      283 32 (m8a_25a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_119 <|
  hr
private theorem m8a_25a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_25a_m11 m8a_25a_m12 m8a_25a_m22
      m8a_25a_m11Col m8a_25a_m12Col m8a_25a_m22Col
      m8a_25a_hsI m8a_25a_hσI m8a_25a_heI
      6 48 1
      187 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_25a_m11 m8a_25a_m12 m8a_25a_m22
      m8a_25a_m11Col m8a_25a_m12Col m8a_25a_m22Col
      m8a_25a_hsI m8a_25a_hσI m8a_25a_heI
      6 48 1
      175 16 (m8a_25a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_179 <|
  hr
private theorem m8a_25a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_25a_m11 m8a_25a_m12 m8a_25a_m22
      m8a_25a_m11Col m8a_25a_m12Col m8a_25a_m22Col
      m8a_25a_hsI m8a_25a_hσI m8a_25a_heI
      6 48 1
      187 8 m8a_25a_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_25a_ev6_207 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8a_25a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_25a_m11 m8a_25a_m12 m8a_25a_m22
      m8a_25a_m11Col m8a_25a_m12Col m8a_25a_m22Col
      m8a_25a_hsI m8a_25a_hσI m8a_25a_heI
      6 48 1
      7 1 m8a_25a_ev6_boxes = true :=
  m8a_25a_ev6_ok_s0 <|
  m8a_25a_ev6_ok_s1 <|
  m8a_25a_ev6_ok_s2 <|
  m8a_25a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
