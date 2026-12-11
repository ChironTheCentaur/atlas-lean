/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC09aCore

/-!
# Mixed Even Chunk 3 for `[0.516,0.5165]x[1.3785,1.379]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9sc_09a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_09a_ev6_0 :
    m9sc_09a_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_1 :
    m9sc_09a_evBoxOk 6 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_2 :
    m9sc_09a_evBoxOk 6 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_3 :
    m9sc_09a_evBoxOk 6 ⟨450, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_4 :
    m9sc_09a_evBoxOk 6 ⟨451, 452, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_5 :
    m9sc_09a_evBoxOk 6 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_6 :
    m9sc_09a_evBoxOk 6 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_7 :
    m9sc_09a_evBoxOk 6 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_8 :
    m9sc_09a_evBoxOk 6 ⟨455, 456, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_9 :
    m9sc_09a_evBoxOk 6 ⟨456, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_10 :
    m9sc_09a_evBoxOk 6 ⟨457, 458, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_11 :
    m9sc_09a_evBoxOk 6 ⟨458, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_12 :
    m9sc_09a_evBoxOk 6 ⟨459, 460, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_13 :
    m9sc_09a_evBoxOk 6 ⟨230, 231, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_14 :
    m9sc_09a_evBoxOk 6 ⟨231, 232, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_15 :
    m9sc_09a_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_16 :
    m9sc_09a_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_17 :
    m9sc_09a_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_18 :
    m9sc_09a_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_19 :
    m9sc_09a_evBoxOk 6 ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_20 :
    m9sc_09a_evBoxOk 6 ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_21 :
    m9sc_09a_evBoxOk 6 ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_22 :
    m9sc_09a_evBoxOk 6 ⟨239, 240, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_23 :
    m9sc_09a_evBoxOk 6 ⟨240, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_24 :
    m9sc_09a_evBoxOk 6 ⟨241, 242, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_25 :
    m9sc_09a_evBoxOk 6 ⟨242, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_26 :
    m9sc_09a_evBoxOk 6 ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_27 :
    m9sc_09a_evBoxOk 6 ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_28 :
    m9sc_09a_evBoxOk 6 ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_29 :
    m9sc_09a_evBoxOk 6 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_30 :
    m9sc_09a_evBoxOk 6 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_31 :
    m9sc_09a_evBoxOk 6 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_32 :
    m9sc_09a_evBoxOk 6 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_33 :
    m9sc_09a_evBoxOk 6 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_34 :
    m9sc_09a_evBoxOk 6 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_35 :
    m9sc_09a_evBoxOk 6 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_36 :
    m9sc_09a_evBoxOk 6 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_37 :
    m9sc_09a_evBoxOk 6 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_38 :
    m9sc_09a_evBoxOk 6 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_39 :
    m9sc_09a_evBoxOk 6 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_40 :
    m9sc_09a_evBoxOk 6 ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_41 :
    m9sc_09a_evBoxOk 6 ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_42 :
    m9sc_09a_evBoxOk 6 ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_43 :
    m9sc_09a_evBoxOk 6 ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_44 :
    m9sc_09a_evBoxOk 6 ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_45 :
    m9sc_09a_evBoxOk 6 ⟨262, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_46 :
    m9sc_09a_evBoxOk 6 ⟨263, 264, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_47 :
    m9sc_09a_evBoxOk 6 ⟨264, 265, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_48 :
    m9sc_09a_evBoxOk 6 ⟨265, 266, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_49 :
    m9sc_09a_evBoxOk 6 ⟨266, 267, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_50 :
    m9sc_09a_evBoxOk 6 ⟨267, 268, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_51 :
    m9sc_09a_evBoxOk 6 ⟨268, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_52 :
    m9sc_09a_evBoxOk 6 ⟨269, 270, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_53 :
    m9sc_09a_evBoxOk 6 ⟨270, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_54 :
    m9sc_09a_evBoxOk 6 ⟨271, 272, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_55 :
    m9sc_09a_evBoxOk 6 ⟨272, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_56 :
    m9sc_09a_evBoxOk 6 ⟨273, 274, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_57 :
    m9sc_09a_evBoxOk 6 ⟨274, 275, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_58 :
    m9sc_09a_evBoxOk 6 ⟨275, 276, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_59 :
    m9sc_09a_evBoxOk 6 ⟨276, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_60 :
    m9sc_09a_evBoxOk 6 ⟨277, 278, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_61 :
    m9sc_09a_evBoxOk 6 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_62 :
    m9sc_09a_evBoxOk 6 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_63 :
    m9sc_09a_evBoxOk 6 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_64 :
    m9sc_09a_evBoxOk 6 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_65 :
    m9sc_09a_evBoxOk 6 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_66 :
    m9sc_09a_evBoxOk 6 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_67 :
    m9sc_09a_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_68 :
    m9sc_09a_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_69 :
    m9sc_09a_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_70 :
    m9sc_09a_evBoxOk 6 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_71 :
    m9sc_09a_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_72 :
    m9sc_09a_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_73 :
    m9sc_09a_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_74 :
    m9sc_09a_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_75 :
    m9sc_09a_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_76 :
    m9sc_09a_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_77 :
    m9sc_09a_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_78 :
    m9sc_09a_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_79 :
    m9sc_09a_evBoxOk 6 ⟨296, 297, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_80 :
    m9sc_09a_evBoxOk 6 ⟨297, 298, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_81 :
    m9sc_09a_evBoxOk 6 ⟨298, 299, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_82 :
    m9sc_09a_evBoxOk 6 ⟨299, 300, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_83 :
    m9sc_09a_evBoxOk 6 ⟨300, 301, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_84 :
    m9sc_09a_evBoxOk 6 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_85 :
    m9sc_09a_evBoxOk 6 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_86 :
    m9sc_09a_evBoxOk 6 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_87 :
    m9sc_09a_evBoxOk 6 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_88 :
    m9sc_09a_evBoxOk 6 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_89 :
    m9sc_09a_evBoxOk 6 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_90 :
    m9sc_09a_evBoxOk 6 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_91 :
    m9sc_09a_evBoxOk 6 ⟨609, 610, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_92 :
    m9sc_09a_evBoxOk 6 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_93 :
    m9sc_09a_evBoxOk 6 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_94 :
    m9sc_09a_evBoxOk 6 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_95 :
    m9sc_09a_evBoxOk 6 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_96 :
    m9sc_09a_evBoxOk 6 ⟨614, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_97 :
    m9sc_09a_evBoxOk 6 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_98 :
    m9sc_09a_evBoxOk 6 ⟨616, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_99 :
    m9sc_09a_evBoxOk 6 ⟨617, 618, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_100 :
    m9sc_09a_evBoxOk 6 ⟨618, 619, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_101 :
    m9sc_09a_evBoxOk 6 ⟨619, 620, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_102 :
    m9sc_09a_evBoxOk 6 ⟨620, 621, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_103 :
    m9sc_09a_evBoxOk 6 ⟨621, 622, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_104 :
    m9sc_09a_evBoxOk 6 ⟨622, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_105 :
    m9sc_09a_evBoxOk 6 ⟨623, 624, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_106 :
    m9sc_09a_evBoxOk 6 ⟨624, 625, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_107 :
    m9sc_09a_evBoxOk 6 ⟨625, 626, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_108 :
    m9sc_09a_evBoxOk 6 ⟨626, 627, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_109 :
    m9sc_09a_evBoxOk 6 ⟨627, 628, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_110 :
    m9sc_09a_evBoxOk 6 ⟨1256, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_111 :
    m9sc_09a_evBoxOk 6 ⟨1257, 1258, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_112 :
    m9sc_09a_evBoxOk 6 ⟨1258, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_113 :
    m9sc_09a_evBoxOk 6 ⟨1259, 1260, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_114 :
    m9sc_09a_evBoxOk 6 ⟨1260, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_115 :
    m9sc_09a_evBoxOk 6 ⟨1261, 1262, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_116 :
    m9sc_09a_evBoxOk 6 ⟨1262, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_117 :
    m9sc_09a_evBoxOk 6 ⟨1263, 1264, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_118 :
    m9sc_09a_evBoxOk 6 ⟨1264, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_119 :
    m9sc_09a_evBoxOk 6 ⟨1265, 1266, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_120 :
    m9sc_09a_evBoxOk 6 ⟨1266, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_121 :
    m9sc_09a_evBoxOk 6 ⟨1267, 1268, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_122 :
    m9sc_09a_evBoxOk 6 ⟨1268, 1269, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_123 :
    m9sc_09a_evBoxOk 6 ⟨1269, 1270, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_124 :
    m9sc_09a_evBoxOk 6 ⟨1270, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_125 :
    m9sc_09a_evBoxOk 6 ⟨1271, 1272, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_126 :
    m9sc_09a_evBoxOk 6 ⟨1272, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_127 :
    m9sc_09a_evBoxOk 6 ⟨1273, 1274, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_128 :
    m9sc_09a_evBoxOk 6 ⟨1274, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_129 :
    m9sc_09a_evBoxOk 6 ⟨1275, 1276, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_130 :
    m9sc_09a_evBoxOk 6 ⟨1276, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_131 :
    m9sc_09a_evBoxOk 6 ⟨1277, 1278, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_132 :
    m9sc_09a_evBoxOk 6 ⟨1278, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_133 :
    m9sc_09a_evBoxOk 6 ⟨1279, 1280, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_134 :
    m9sc_09a_evBoxOk 6 ⟨1280, 1281, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_135 :
    m9sc_09a_evBoxOk 6 ⟨1281, 1282, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_136 :
    m9sc_09a_evBoxOk 6 ⟨1282, 1283, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_137 :
    m9sc_09a_evBoxOk 6 ⟨1283, 1285, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_138 :
    m9sc_09a_evBoxOk 6 ⟨1285, 1287, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_139 :
    m9sc_09a_evBoxOk 6 ⟨1287, 1289, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_140 :
    m9sc_09a_evBoxOk 6 ⟨1289, 1291, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_141 :
    m9sc_09a_evBoxOk 6 ⟨1291, 1293, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_142 :
    m9sc_09a_evBoxOk 6 ⟨1293, 1295, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_143 :
    m9sc_09a_evBoxOk 6 ⟨1295, 1297, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_144 :
    m9sc_09a_evBoxOk 6 ⟨1297, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_145 :
    m9sc_09a_evBoxOk 6 ⟨1299, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_146 :
    m9sc_09a_evBoxOk 6 ⟨1301, 1303, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_147 :
    m9sc_09a_evBoxOk 6 ⟨1303, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_148 :
    m9sc_09a_evBoxOk 6 ⟨1305, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_149 :
    m9sc_09a_evBoxOk 6 ⟨1307, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_150 :
    m9sc_09a_evBoxOk 6 ⟨1309, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_151 :
    m9sc_09a_evBoxOk 6 ⟨1311, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_152 :
    m9sc_09a_evBoxOk 6 ⟨1313, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_153 :
    m9sc_09a_evBoxOk 6 ⟨1315, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_154 :
    m9sc_09a_evBoxOk 6 ⟨1317, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_155 :
    m9sc_09a_evBoxOk 6 ⟨1319, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_156 :
    m9sc_09a_evBoxOk 6 ⟨1321, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_157 :
    m9sc_09a_evBoxOk 6 ⟨1323, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_158 :
    m9sc_09a_evBoxOk 6 ⟨1325, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_159 :
    m9sc_09a_evBoxOk 6 ⟨1327, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_160 :
    m9sc_09a_evBoxOk 6 ⟨1329, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_161 :
    m9sc_09a_evBoxOk 6 ⟨1331, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_162 :
    m9sc_09a_evBoxOk 6 ⟨1333, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_163 :
    m9sc_09a_evBoxOk 6 ⟨1335, 1339, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_164 :
    m9sc_09a_evBoxOk 6 ⟨1339, 1343, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_165 :
    m9sc_09a_evBoxOk 6 ⟨1343, 1347, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_166 :
    m9sc_09a_evBoxOk 6 ⟨1347, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_167 :
    m9sc_09a_evBoxOk 6 ⟨1351, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_168 :
    m9sc_09a_evBoxOk 6 ⟨1355, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_169 :
    m9sc_09a_evBoxOk 6 ⟨1359, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_170 :
    m9sc_09a_evBoxOk 6 ⟨1363, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_171 :
    m9sc_09a_evBoxOk 6 ⟨1367, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_172 :
    m9sc_09a_evBoxOk 6 ⟨1371, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_173 :
    m9sc_09a_evBoxOk 6 ⟨1375, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_174 :
    m9sc_09a_evBoxOk 6 ⟨1379, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_175 :
    m9sc_09a_evBoxOk 6 ⟨1383, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_176 :
    m9sc_09a_evBoxOk 6 ⟨1387, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_177 :
    m9sc_09a_evBoxOk 6 ⟨1391, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_178 :
    m9sc_09a_evBoxOk 6 ⟨1395, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_179 :
    m9sc_09a_evBoxOk 6 ⟨1399, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_180 :
    m9sc_09a_evBoxOk 6 ⟨1403, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_181 :
    m9sc_09a_evBoxOk 6 ⟨1407, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_182 :
    m9sc_09a_evBoxOk 6 ⟨1411, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_183 :
    m9sc_09a_evBoxOk 6 ⟨1415, 1419, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_184 :
    m9sc_09a_evBoxOk 6 ⟨1419, 1423, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_185 :
    m9sc_09a_evBoxOk 6 ⟨1423, 1427, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_186 :
    m9sc_09a_evBoxOk 6 ⟨1427, 1431, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_187 :
    m9sc_09a_evBoxOk 6 ⟨1431, 1435, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_188 :
    m9sc_09a_evBoxOk 6 ⟨1435, 1439, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_189 :
    m9sc_09a_evBoxOk 6 ⟨1439, 1443, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_190 :
    m9sc_09a_evBoxOk 6 ⟨1443, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_191 :
    m9sc_09a_evBoxOk 6 ⟨1447, 1451, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_192 :
    m9sc_09a_evBoxOk 6 ⟨1451, 1459, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_193 :
    m9sc_09a_evBoxOk 6 ⟨1459, 1467, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_194 :
    m9sc_09a_evBoxOk 6 ⟨1467, 1475, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_195 :
    m9sc_09a_evBoxOk 6 ⟨1475, 1483, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_196 :
    m9sc_09a_evBoxOk 6 ⟨1483, 1491, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_197 :
    m9sc_09a_evBoxOk 6 ⟨1491, 1499, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_198 :
    m9sc_09a_evBoxOk 6 ⟨1499, 1507, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_199 :
    m9sc_09a_evBoxOk 6 ⟨1507, 1515, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_200 :
    m9sc_09a_evBoxOk 6 ⟨1515, 1523, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_201 :
    m9sc_09a_evBoxOk 6 ⟨1523, 1531, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_202 :
    m9sc_09a_evBoxOk 6 ⟨1531, 1539, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_203 :
    m9sc_09a_evBoxOk 6 ⟨1539, 1547, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_204 :
    m9sc_09a_evBoxOk 6 ⟨1547, 1555, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_205 :
    m9sc_09a_evBoxOk 6 ⟨1555, 1563, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_206 :
    m9sc_09a_evBoxOk 6 ⟨1563, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_207 :
    m9sc_09a_evBoxOk 6 ⟨1571, 1579, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_208 :
    m9sc_09a_evBoxOk 6 ⟨1579, 1587, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_209 :
    m9sc_09a_evBoxOk 6 ⟨1587, 1595, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_210 :
    m9sc_09a_evBoxOk 6 ⟨1595, 1603, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_211 :
    m9sc_09a_evBoxOk 6 ⟨1603, 1611, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_212 :
    m9sc_09a_evBoxOk 6 ⟨1611, 1619, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_213 :
    m9sc_09a_evBoxOk 6 ⟨1619, 1627, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_214 :
    m9sc_09a_evBoxOk 6 ⟨1627, 1635, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_215 :
    m9sc_09a_evBoxOk 6 ⟨1635, 1643, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_216 :
    m9sc_09a_evBoxOk 6 ⟨1643, 1651, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_217 :
    m9sc_09a_evBoxOk 6 ⟨1651, 1659, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_218 :
    m9sc_09a_evBoxOk 6 ⟨1659, 1667, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_219 :
    m9sc_09a_evBoxOk 6 ⟨1667, 1675, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_220 :
    m9sc_09a_evBoxOk 6 ⟨1675, 1691, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_221 :
    m9sc_09a_evBoxOk 6 ⟨1691, 1707, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_222 :
    m9sc_09a_evBoxOk 6 ⟨1707, 1723, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_223 :
    m9sc_09a_evBoxOk 6 ⟨1723, 1739, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_224 :
    m9sc_09a_evBoxOk 6 ⟨1739, 1755, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_225 :
    m9sc_09a_evBoxOk 6 ⟨1755, 1771, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_226 :
    m9sc_09a_evBoxOk 6 ⟨1771, 1787, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_227 :
    m9sc_09a_evBoxOk 6 ⟨1787, 1803, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_228 :
    m9sc_09a_evBoxOk 6 ⟨1803, 1819, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_229 :
    m9sc_09a_evBoxOk 6 ⟨1819, 1835, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_230 :
    m9sc_09a_evBoxOk 6 ⟨1835, 1851, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_231 :
    m9sc_09a_evBoxOk 6 ⟨1851, 1867, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_232 :
    m9sc_09a_evBoxOk 6 ⟨1867, 1883, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_233 :
    m9sc_09a_evBoxOk 6 ⟨1883, 1899, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_234 :
    m9sc_09a_evBoxOk 6 ⟨1899, 1915, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_235 :
    m9sc_09a_evBoxOk 6 ⟨1915, 1931, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_236 :
    m9sc_09a_evBoxOk 6 ⟨1931, 1947, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_237 :
    m9sc_09a_evBoxOk 6 ⟨1947, 1963, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_238 :
    m9sc_09a_evBoxOk 6 ⟨1963, 1979, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_239 :
    m9sc_09a_evBoxOk 6 ⟨1979, 1995, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_240 :
    m9sc_09a_evBoxOk 6 ⟨1995, 2011, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_241 :
    m9sc_09a_evBoxOk 6 ⟨2011, 2027, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_242 :
    m9sc_09a_evBoxOk 6 ⟨2027, 2043, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_243 :
    m9sc_09a_evBoxOk 6 ⟨2043, 2059, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_244 :
    m9sc_09a_evBoxOk 6 ⟨2059, 2091, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_245 :
    m9sc_09a_evBoxOk 6 ⟨2091, 2123, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_246 :
    m9sc_09a_evBoxOk 6 ⟨2123, 2155, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_247 :
    m9sc_09a_evBoxOk 6 ⟨2155, 2187, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_248 :
    m9sc_09a_evBoxOk 6 ⟨2187, 2219, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_249 :
    m9sc_09a_evBoxOk 6 ⟨2219, 2251, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_250 :
    m9sc_09a_evBoxOk 6 ⟨2251, 2283, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_251 :
    m9sc_09a_evBoxOk 6 ⟨2283, 2315, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_252 :
    m9sc_09a_evBoxOk 6 ⟨2315, 2347, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_253 :
    m9sc_09a_evBoxOk 6 ⟨2347, 2379, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_254 :
    m9sc_09a_evBoxOk 6 ⟨2379, 2411, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_255 :
    m9sc_09a_evBoxOk 6 ⟨2411, 2443, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_256 :
    m9sc_09a_evBoxOk 6 ⟨2443, 2475, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_257 :
    m9sc_09a_evBoxOk 6 ⟨2475, 2507, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_258 :
    m9sc_09a_evBoxOk 6 ⟨2507, 2539, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_259 :
    m9sc_09a_evBoxOk 6 ⟨2539, 2571, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_260 :
    m9sc_09a_evBoxOk 6 ⟨2571, 2603, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_261 :
    m9sc_09a_evBoxOk 6 ⟨2603, 2635, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_262 :
    m9sc_09a_evBoxOk 6 ⟨2635, 2667, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_263 :
    m9sc_09a_evBoxOk 6 ⟨2667, 2699, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_264 :
    m9sc_09a_evBoxOk 6 ⟨2699, 2731, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_265 :
    m9sc_09a_evBoxOk 6 ⟨2731, 2763, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_266 :
    m9sc_09a_evBoxOk 6 ⟨2763, 2827, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_267 :
    m9sc_09a_evBoxOk 6 ⟨2827, 2891, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_268 :
    m9sc_09a_evBoxOk 6 ⟨2891, 2955, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_269 :
    m9sc_09a_evBoxOk 6 ⟨2955, 3019, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_270 :
    m9sc_09a_evBoxOk 6 ⟨3019, 3083, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_271 :
    m9sc_09a_evBoxOk 6 ⟨3083, 3147, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_272 :
    m9sc_09a_evBoxOk 6 ⟨3147, 3211, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_273 :
    m9sc_09a_evBoxOk 6 ⟨3211, 3275, 128, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_274 :
    m9sc_09a_evBoxOk 6 ⟨3275, 3339, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_275 :
    m9sc_09a_evBoxOk 6 ⟨3339, 3403, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_276 :
    m9sc_09a_evBoxOk 6 ⟨3403, 3467, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_277 :
    m9sc_09a_evBoxOk 6 ⟨3467, 3531, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_278 :
    m9sc_09a_evBoxOk 6 ⟨3531, 3595, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_279 :
    m9sc_09a_evBoxOk 6 ⟨3595, 3659, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_280 :
    m9sc_09a_evBoxOk 6 ⟨3659, 3723, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_281 :
    m9sc_09a_evBoxOk 6 ⟨3723, 3787, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_282 :
    m9sc_09a_evBoxOk 6 ⟨3787, 3851, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_283 :
    m9sc_09a_evBoxOk 6 ⟨3851, 3915, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_284 :
    m9sc_09a_evBoxOk 6 ⟨3915, 3979, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_285 :
    m9sc_09a_evBoxOk 6 ⟨3979, 4043, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_286 :
    m9sc_09a_evBoxOk 6 ⟨4043, 4107, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_287 :
    m9sc_09a_evBoxOk 6 ⟨4107, 4171, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_288 :
    m9sc_09a_evBoxOk 6 ⟨4171, 4235, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_289 :
    m9sc_09a_evBoxOk 6 ⟨4235, 4363, 128, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_290 :
    m9sc_09a_evBoxOk 6 ⟨4363, 4491, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_291 :
    m9sc_09a_evBoxOk 6 ⟨4491, 4619, 128, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_292 :
    m9sc_09a_evBoxOk 6 ⟨4619, 4747, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_293 :
    m9sc_09a_evBoxOk 6 ⟨4747, 4875, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_294 :
    m9sc_09a_evBoxOk 6 ⟨4875, 5003, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_295 :
    m9sc_09a_evBoxOk 6 ⟨5003, 5131, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_296 :
    m9sc_09a_evBoxOk 6 ⟨5131, 5259, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_297 :
    m9sc_09a_evBoxOk 6 ⟨5259, 5387, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_298 :
    m9sc_09a_evBoxOk 6 ⟨5387, 5515, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_299 :
    m9sc_09a_evBoxOk 6 ⟨5515, 5643, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_300 :
    m9sc_09a_evBoxOk 6 ⟨5643, 5771, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_301 :
    m9sc_09a_evBoxOk 6 ⟨5771, 5899, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_302 :
    m9sc_09a_evBoxOk 6 ⟨11798, 12043, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_303 :
    m9sc_09a_evBoxOk 6 ⟨12043, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09a_m11 m9sc_09a_m12 m9sc_09a_m22
      m9sc_09a_m11Col m9sc_09a_m12Col m9sc_09a_m22Col
      m9sc_09a_hsI m9sc_09a_hσI m9sc_09a_heI
      6 48 1
      277 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09a_m11 m9sc_09a_m12 m9sc_09a_m22
      m9sc_09a_m11Col m9sc_09a_m12Col m9sc_09a_m22Col
      m9sc_09a_hsI m9sc_09a_hσI m9sc_09a_heI
      6 48 1
      7 1 (m9sc_09a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_59 <|
  hr
private theorem m9sc_09a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09a_m11 m9sc_09a_m12 m9sc_09a_m22
      m9sc_09a_m11Col m9sc_09a_m12Col m9sc_09a_m22Col
      m9sc_09a_hsI m9sc_09a_hσI m9sc_09a_heI
      6 48 1
      1266 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09a_m11 m9sc_09a_m12 m9sc_09a_m22
      m9sc_09a_m11Col m9sc_09a_m12Col m9sc_09a_m22Col
      m9sc_09a_hsI m9sc_09a_hσI m9sc_09a_heI
      6 48 1
      277 32 (m9sc_09a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_119 <|
  hr
private theorem m9sc_09a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09a_m11 m9sc_09a_m12 m9sc_09a_m22
      m9sc_09a_m11Col m9sc_09a_m12Col m9sc_09a_m22Col
      m9sc_09a_hsI m9sc_09a_hσI m9sc_09a_heI
      6 48 1
      1403 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09a_m11 m9sc_09a_m12 m9sc_09a_m22
      m9sc_09a_m11Col m9sc_09a_m12Col m9sc_09a_m22Col
      m9sc_09a_hsI m9sc_09a_hσI m9sc_09a_heI
      6 48 1
      1266 128 (m9sc_09a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_179 <|
  hr
private theorem m9sc_09a_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09a_m11 m9sc_09a_m12 m9sc_09a_m22
      m9sc_09a_m11Col m9sc_09a_m12Col m9sc_09a_m22Col
      m9sc_09a_hsI m9sc_09a_hσI m9sc_09a_heI
      6 48 1
      1995 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09a_m11 m9sc_09a_m12 m9sc_09a_m22
      m9sc_09a_m11Col m9sc_09a_m12Col m9sc_09a_m22Col
      m9sc_09a_hsI m9sc_09a_hσI m9sc_09a_heI
      6 48 1
      1403 128 (m9sc_09a_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_239 <|
  hr
private theorem m9sc_09a_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09a_m11 m9sc_09a_m12 m9sc_09a_m22
      m9sc_09a_m11Col m9sc_09a_m12Col m9sc_09a_m22Col
      m9sc_09a_hsI m9sc_09a_hσI m9sc_09a_heI
      6 48 1
      5643 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09a_m11 m9sc_09a_m12 m9sc_09a_m22
      m9sc_09a_m11Col m9sc_09a_m12Col m9sc_09a_m22Col
      m9sc_09a_hsI m9sc_09a_hσI m9sc_09a_heI
      6 48 1
      1995 128 (m9sc_09a_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_299 <|
  hr
private theorem m9sc_09a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09a_m11 m9sc_09a_m12 m9sc_09a_m22
      m9sc_09a_m11Col m9sc_09a_m12Col m9sc_09a_m22Col
      m9sc_09a_hsI m9sc_09a_hσI m9sc_09a_heI
      6 48 1
      5643 128 m9sc_09a_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09a_ev6_303 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9sc_09a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09a_m11 m9sc_09a_m12 m9sc_09a_m22
      m9sc_09a_m11Col m9sc_09a_m12Col m9sc_09a_m22Col
      m9sc_09a_hsI m9sc_09a_hσI m9sc_09a_heI
      6 48 1
      7 1 m9sc_09a_ev6_boxes = true :=
  m9sc_09a_ev6_ok_s0 <|
  m9sc_09a_ev6_ok_s1 <|
  m9sc_09a_ev6_ok_s2 <|
  m9sc_09a_ev6_ok_s3 <|
  m9sc_09a_ev6_ok_s4 <|
  m9sc_09a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
