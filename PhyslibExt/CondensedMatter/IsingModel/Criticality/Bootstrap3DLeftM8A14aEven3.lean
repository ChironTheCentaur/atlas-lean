/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A14aCore

/-!
# Mixed Even Chunk 3 for `[0.515,0.516]x[1.27,1.2725]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m8a_14a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_14a_ev6_0 :
    m8a_14a_evBoxOk 6 ⟨448, 449, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_1 :
    m8a_14a_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_2 :
    m8a_14a_evBoxOk 6 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_3 :
    m8a_14a_evBoxOk 6 ⟨451, 452, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_4 :
    m8a_14a_evBoxOk 6 ⟨226, 227, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_5 :
    m8a_14a_evBoxOk 6 ⟨227, 228, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_6 :
    m8a_14a_evBoxOk 6 ⟨228, 229, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_7 :
    m8a_14a_evBoxOk 6 ⟨229, 230, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_8 :
    m8a_14a_evBoxOk 6 ⟨230, 231, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_9 :
    m8a_14a_evBoxOk 6 ⟨231, 232, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_10 :
    m8a_14a_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_11 :
    m8a_14a_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_12 :
    m8a_14a_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_13 :
    m8a_14a_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_14 :
    m8a_14a_evBoxOk 6 ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_15 :
    m8a_14a_evBoxOk 6 ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_16 :
    m8a_14a_evBoxOk 6 ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_17 :
    m8a_14a_evBoxOk 6 ⟨239, 240, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_18 :
    m8a_14a_evBoxOk 6 ⟨240, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_19 :
    m8a_14a_evBoxOk 6 ⟨241, 242, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_20 :
    m8a_14a_evBoxOk 6 ⟨242, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_21 :
    m8a_14a_evBoxOk 6 ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_22 :
    m8a_14a_evBoxOk 6 ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_23 :
    m8a_14a_evBoxOk 6 ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_24 :
    m8a_14a_evBoxOk 6 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_25 :
    m8a_14a_evBoxOk 6 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_26 :
    m8a_14a_evBoxOk 6 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_27 :
    m8a_14a_evBoxOk 6 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_28 :
    m8a_14a_evBoxOk 6 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_29 :
    m8a_14a_evBoxOk 6 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_30 :
    m8a_14a_evBoxOk 6 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_31 :
    m8a_14a_evBoxOk 6 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_32 :
    m8a_14a_evBoxOk 6 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_33 :
    m8a_14a_evBoxOk 6 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_34 :
    m8a_14a_evBoxOk 6 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_35 :
    m8a_14a_evBoxOk 6 ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_36 :
    m8a_14a_evBoxOk 6 ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_37 :
    m8a_14a_evBoxOk 6 ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_38 :
    m8a_14a_evBoxOk 6 ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_39 :
    m8a_14a_evBoxOk 6 ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_40 :
    m8a_14a_evBoxOk 6 ⟨262, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_41 :
    m8a_14a_evBoxOk 6 ⟨263, 264, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_42 :
    m8a_14a_evBoxOk 6 ⟨264, 265, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_43 :
    m8a_14a_evBoxOk 6 ⟨265, 266, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_44 :
    m8a_14a_evBoxOk 6 ⟨266, 267, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_45 :
    m8a_14a_evBoxOk 6 ⟨267, 268, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_46 :
    m8a_14a_evBoxOk 6 ⟨268, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_47 :
    m8a_14a_evBoxOk 6 ⟨269, 270, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_48 :
    m8a_14a_evBoxOk 6 ⟨270, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_49 :
    m8a_14a_evBoxOk 6 ⟨271, 272, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_50 :
    m8a_14a_evBoxOk 6 ⟨272, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_51 :
    m8a_14a_evBoxOk 6 ⟨273, 274, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_52 :
    m8a_14a_evBoxOk 6 ⟨274, 275, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_53 :
    m8a_14a_evBoxOk 6 ⟨275, 276, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_54 :
    m8a_14a_evBoxOk 6 ⟨276, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_55 :
    m8a_14a_evBoxOk 6 ⟨277, 278, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_56 :
    m8a_14a_evBoxOk 6 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_57 :
    m8a_14a_evBoxOk 6 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_58 :
    m8a_14a_evBoxOk 6 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_59 :
    m8a_14a_evBoxOk 6 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_60 :
    m8a_14a_evBoxOk 6 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_61 :
    m8a_14a_evBoxOk 6 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_62 :
    m8a_14a_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_63 :
    m8a_14a_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_64 :
    m8a_14a_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_65 :
    m8a_14a_evBoxOk 6 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_66 :
    m8a_14a_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_67 :
    m8a_14a_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_68 :
    m8a_14a_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_69 :
    m8a_14a_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_70 :
    m8a_14a_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_71 :
    m8a_14a_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_72 :
    m8a_14a_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_73 :
    m8a_14a_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_74 :
    m8a_14a_evBoxOk 6 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_75 :
    m8a_14a_evBoxOk 6 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_76 :
    m8a_14a_evBoxOk 6 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_77 :
    m8a_14a_evBoxOk 6 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_78 :
    m8a_14a_evBoxOk 6 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_79 :
    m8a_14a_evBoxOk 6 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_80 :
    m8a_14a_evBoxOk 6 ⟨302, 303, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_81 :
    m8a_14a_evBoxOk 6 ⟨303, 304, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_82 :
    m8a_14a_evBoxOk 6 ⟨304, 305, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_83 :
    m8a_14a_evBoxOk 6 ⟨305, 306, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_84 :
    m8a_14a_evBoxOk 6 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_85 :
    m8a_14a_evBoxOk 6 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_86 :
    m8a_14a_evBoxOk 6 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_87 :
    m8a_14a_evBoxOk 6 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_88 :
    m8a_14a_evBoxOk 6 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_89 :
    m8a_14a_evBoxOk 6 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_90 :
    m8a_14a_evBoxOk 6 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_91 :
    m8a_14a_evBoxOk 6 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_92 :
    m8a_14a_evBoxOk 6 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_93 :
    m8a_14a_evBoxOk 6 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_94 :
    m8a_14a_evBoxOk 6 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_95 :
    m8a_14a_evBoxOk 6 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_96 :
    m8a_14a_evBoxOk 6 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_97 :
    m8a_14a_evBoxOk 6 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_98 :
    m8a_14a_evBoxOk 6 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_99 :
    m8a_14a_evBoxOk 6 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_100 :
    m8a_14a_evBoxOk 6 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_101 :
    m8a_14a_evBoxOk 6 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_102 :
    m8a_14a_evBoxOk 6 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_103 :
    m8a_14a_evBoxOk 6 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_104 :
    m8a_14a_evBoxOk 6 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_105 :
    m8a_14a_evBoxOk 6 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_106 :
    m8a_14a_evBoxOk 6 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_107 :
    m8a_14a_evBoxOk 6 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_108 :
    m8a_14a_evBoxOk 6 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_109 :
    m8a_14a_evBoxOk 6 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_110 :
    m8a_14a_evBoxOk 6 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_111 :
    m8a_14a_evBoxOk 6 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_112 :
    m8a_14a_evBoxOk 6 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_113 :
    m8a_14a_evBoxOk 6 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_114 :
    m8a_14a_evBoxOk 6 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_115 :
    m8a_14a_evBoxOk 6 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_116 :
    m8a_14a_evBoxOk 6 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_117 :
    m8a_14a_evBoxOk 6 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_118 :
    m8a_14a_evBoxOk 6 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_119 :
    m8a_14a_evBoxOk 6 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_120 :
    m8a_14a_evBoxOk 6 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_121 :
    m8a_14a_evBoxOk 6 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_122 :
    m8a_14a_evBoxOk 6 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_123 :
    m8a_14a_evBoxOk 6 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_124 :
    m8a_14a_evBoxOk 6 ⟨346, 347, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_125 :
    m8a_14a_evBoxOk 6 ⟨347, 348, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_126 :
    m8a_14a_evBoxOk 6 ⟨174, 175, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_127 :
    m8a_14a_evBoxOk 6 ⟨175, 176, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_128 :
    m8a_14a_evBoxOk 6 ⟨176, 177, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_129 :
    m8a_14a_evBoxOk 6 ⟨177, 178, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_130 :
    m8a_14a_evBoxOk 6 ⟨178, 179, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_131 :
    m8a_14a_evBoxOk 6 ⟨179, 180, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_132 :
    m8a_14a_evBoxOk 6 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_133 :
    m8a_14a_evBoxOk 6 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_134 :
    m8a_14a_evBoxOk 6 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_135 :
    m8a_14a_evBoxOk 6 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_136 :
    m8a_14a_evBoxOk 6 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_137 :
    m8a_14a_evBoxOk 6 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_138 :
    m8a_14a_evBoxOk 6 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_139 :
    m8a_14a_evBoxOk 6 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_140 :
    m8a_14a_evBoxOk 6 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_141 :
    m8a_14a_evBoxOk 6 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_142 :
    m8a_14a_evBoxOk 6 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_143 :
    m8a_14a_evBoxOk 6 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_144 :
    m8a_14a_evBoxOk 6 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_145 :
    m8a_14a_evBoxOk 6 ⟨193, 195, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_146 :
    m8a_14a_evBoxOk 6 ⟨195, 197, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_147 :
    m8a_14a_evBoxOk 6 ⟨197, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_148 :
    m8a_14a_evBoxOk 6 ⟨199, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_149 :
    m8a_14a_evBoxOk 6 ⟨201, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_150 :
    m8a_14a_evBoxOk 6 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_151 :
    m8a_14a_evBoxOk 6 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_152 :
    m8a_14a_evBoxOk 6 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_153 :
    m8a_14a_evBoxOk 6 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_154 :
    m8a_14a_evBoxOk 6 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_155 :
    m8a_14a_evBoxOk 6 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_156 :
    m8a_14a_evBoxOk 6 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_157 :
    m8a_14a_evBoxOk 6 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_158 :
    m8a_14a_evBoxOk 6 ⟨219, 221, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_159 :
    m8a_14a_evBoxOk 6 ⟨221, 223, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_160 :
    m8a_14a_evBoxOk 6 ⟨223, 225, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_161 :
    m8a_14a_evBoxOk 6 ⟨225, 227, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_162 :
    m8a_14a_evBoxOk 6 ⟨227, 229, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_163 :
    m8a_14a_evBoxOk 6 ⟨229, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_164 :
    m8a_14a_evBoxOk 6 ⟨233, 237, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_165 :
    m8a_14a_evBoxOk 6 ⟨237, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_166 :
    m8a_14a_evBoxOk 6 ⟨241, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_167 :
    m8a_14a_evBoxOk 6 ⟨245, 249, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_168 :
    m8a_14a_evBoxOk 6 ⟨249, 253, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_169 :
    m8a_14a_evBoxOk 6 ⟨253, 257, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_170 :
    m8a_14a_evBoxOk 6 ⟨257, 261, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_171 :
    m8a_14a_evBoxOk 6 ⟨261, 265, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_172 :
    m8a_14a_evBoxOk 6 ⟨265, 269, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_173 :
    m8a_14a_evBoxOk 6 ⟨269, 273, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_174 :
    m8a_14a_evBoxOk 6 ⟨273, 277, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_175 :
    m8a_14a_evBoxOk 6 ⟨277, 281, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_176 :
    m8a_14a_evBoxOk 6 ⟨281, 285, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_177 :
    m8a_14a_evBoxOk 6 ⟨285, 289, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_178 :
    m8a_14a_evBoxOk 6 ⟨289, 293, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_179 :
    m8a_14a_evBoxOk 6 ⟨293, 297, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_180 :
    m8a_14a_evBoxOk 6 ⟨297, 305, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_181 :
    m8a_14a_evBoxOk 6 ⟨305, 313, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_182 :
    m8a_14a_evBoxOk 6 ⟨313, 321, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_183 :
    m8a_14a_evBoxOk 6 ⟨321, 329, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_184 :
    m8a_14a_evBoxOk 6 ⟨329, 337, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_185 :
    m8a_14a_evBoxOk 6 ⟨337, 345, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_186 :
    m8a_14a_evBoxOk 6 ⟨345, 353, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_187 :
    m8a_14a_evBoxOk 6 ⟨353, 361, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_188 :
    m8a_14a_evBoxOk 6 ⟨361, 369, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_189 :
    m8a_14a_evBoxOk 6 ⟨369, 377, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_190 :
    m8a_14a_evBoxOk 6 ⟨377, 385, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_191 :
    m8a_14a_evBoxOk 6 ⟨385, 393, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_192 :
    m8a_14a_evBoxOk 6 ⟨393, 401, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_193 :
    m8a_14a_evBoxOk 6 ⟨401, 409, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_194 :
    m8a_14a_evBoxOk 6 ⟨409, 417, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_195 :
    m8a_14a_evBoxOk 6 ⟨417, 425, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_196 :
    m8a_14a_evBoxOk 6 ⟨425, 433, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_197 :
    m8a_14a_evBoxOk 6 ⟨433, 441, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_198 :
    m8a_14a_evBoxOk 6 ⟨441, 457, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_199 :
    m8a_14a_evBoxOk 6 ⟨457, 473, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_200 :
    m8a_14a_evBoxOk 6 ⟨473, 489, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_201 :
    m8a_14a_evBoxOk 6 ⟨489, 505, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_202 :
    m8a_14a_evBoxOk 6 ⟨505, 521, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_203 :
    m8a_14a_evBoxOk 6 ⟨521, 537, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_204 :
    m8a_14a_evBoxOk 6 ⟨537, 553, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_205 :
    m8a_14a_evBoxOk 6 ⟨553, 569, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_206 :
    m8a_14a_evBoxOk 6 ⟨569, 585, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_207 :
    m8a_14a_evBoxOk 6 ⟨585, 601, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_208 :
    m8a_14a_evBoxOk 6 ⟨601, 617, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_209 :
    m8a_14a_evBoxOk 6 ⟨617, 633, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_210 :
    m8a_14a_evBoxOk 6 ⟨633, 649, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_211 :
    m8a_14a_evBoxOk 6 ⟨649, 665, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_212 :
    m8a_14a_evBoxOk 6 ⟨665, 681, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_213 :
    m8a_14a_evBoxOk 6 ⟨681, 697, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_214 :
    m8a_14a_evBoxOk 6 ⟨697, 713, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_215 :
    m8a_14a_evBoxOk 6 ⟨713, 729, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_216 :
    m8a_14a_evBoxOk 6 ⟨729, 745, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_217 :
    m8a_14a_evBoxOk 6 ⟨745, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_14a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14a_m11 m8a_14a_m12 m8a_14a_m22
      m8a_14a_m11Col m8a_14a_m12Col m8a_14a_m22Col
      m8a_14a_hsI m8a_14a_hσI m8a_14a_heI
      6 48 1
      282 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14a_m11 m8a_14a_m12 m8a_14a_m22
      m8a_14a_m11Col m8a_14a_m12Col m8a_14a_m22Col
      m8a_14a_hsI m8a_14a_hσI m8a_14a_heI
      6 48 1
      7 1 (m8a_14a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_59 <|
  hr
private theorem m8a_14a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14a_m11 m8a_14a_m12 m8a_14a_m22
      m8a_14a_m11Col m8a_14a_m12Col m8a_14a_m22Col
      m8a_14a_hsI m8a_14a_hσI m8a_14a_heI
      6 48 1
      342 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14a_m11 m8a_14a_m12 m8a_14a_m22
      m8a_14a_m11Col m8a_14a_m12Col m8a_14a_m22Col
      m8a_14a_hsI m8a_14a_hσI m8a_14a_heI
      6 48 1
      282 32 (m8a_14a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_119 <|
  hr
private theorem m8a_14a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14a_m11 m8a_14a_m12 m8a_14a_m22
      m8a_14a_m11Col m8a_14a_m12Col m8a_14a_m22Col
      m8a_14a_hsI m8a_14a_hσI m8a_14a_heI
      6 48 1
      297 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14a_m11 m8a_14a_m12 m8a_14a_m22
      m8a_14a_m11Col m8a_14a_m12Col m8a_14a_m22Col
      m8a_14a_hsI m8a_14a_hσI m8a_14a_heI
      6 48 1
      342 32 (m8a_14a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_179 <|
  hr
private theorem m8a_14a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14a_m11 m8a_14a_m12 m8a_14a_m22
      m8a_14a_m11Col m8a_14a_m12Col m8a_14a_m22Col
      m8a_14a_hsI m8a_14a_hσI m8a_14a_heI
      6 48 1
      297 16 m8a_14a_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_14a_ev6_217 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8a_14a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14a_m11 m8a_14a_m12 m8a_14a_m22
      m8a_14a_m11Col m8a_14a_m12Col m8a_14a_m22Col
      m8a_14a_hsI m8a_14a_hσI m8a_14a_heI
      6 48 1
      7 1 m8a_14a_ev6_boxes = true :=
  m8a_14a_ev6_ok_s0 <|
  m8a_14a_ev6_ok_s1 <|
  m8a_14a_ev6_ok_s2 <|
  m8a_14a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
