/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03aCore

/-!
# Mixed Even Chunk 3 for `[0.516,0.5165]x[1.3855,1.386]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t01u_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01u_03a_ev6_0 :
    m9t01u_03a_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_1 :
    m9t01u_03a_evBoxOk 6 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_2 :
    m9t01u_03a_evBoxOk 6 ⟨898, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_3 :
    m9t01u_03a_evBoxOk 6 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_4 :
    m9t01u_03a_evBoxOk 6 ⟨900, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_5 :
    m9t01u_03a_evBoxOk 6 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_6 :
    m9t01u_03a_evBoxOk 6 ⟨451, 452, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_7 :
    m9t01u_03a_evBoxOk 6 ⟨452, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_8 :
    m9t01u_03a_evBoxOk 6 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_9 :
    m9t01u_03a_evBoxOk 6 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_10 :
    m9t01u_03a_evBoxOk 6 ⟨455, 456, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_11 :
    m9t01u_03a_evBoxOk 6 ⟨456, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_12 :
    m9t01u_03a_evBoxOk 6 ⟨457, 458, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_13 :
    m9t01u_03a_evBoxOk 6 ⟨458, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_14 :
    m9t01u_03a_evBoxOk 6 ⟨459, 460, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_15 :
    m9t01u_03a_evBoxOk 6 ⟨230, 231, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_16 :
    m9t01u_03a_evBoxOk 6 ⟨231, 232, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_17 :
    m9t01u_03a_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_18 :
    m9t01u_03a_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_19 :
    m9t01u_03a_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_20 :
    m9t01u_03a_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_21 :
    m9t01u_03a_evBoxOk 6 ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_22 :
    m9t01u_03a_evBoxOk 6 ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_23 :
    m9t01u_03a_evBoxOk 6 ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_24 :
    m9t01u_03a_evBoxOk 6 ⟨239, 240, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_25 :
    m9t01u_03a_evBoxOk 6 ⟨240, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_26 :
    m9t01u_03a_evBoxOk 6 ⟨241, 242, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_27 :
    m9t01u_03a_evBoxOk 6 ⟨242, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_28 :
    m9t01u_03a_evBoxOk 6 ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_29 :
    m9t01u_03a_evBoxOk 6 ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_30 :
    m9t01u_03a_evBoxOk 6 ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_31 :
    m9t01u_03a_evBoxOk 6 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_32 :
    m9t01u_03a_evBoxOk 6 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_33 :
    m9t01u_03a_evBoxOk 6 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_34 :
    m9t01u_03a_evBoxOk 6 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_35 :
    m9t01u_03a_evBoxOk 6 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_36 :
    m9t01u_03a_evBoxOk 6 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_37 :
    m9t01u_03a_evBoxOk 6 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_38 :
    m9t01u_03a_evBoxOk 6 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_39 :
    m9t01u_03a_evBoxOk 6 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_40 :
    m9t01u_03a_evBoxOk 6 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_41 :
    m9t01u_03a_evBoxOk 6 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_42 :
    m9t01u_03a_evBoxOk 6 ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_43 :
    m9t01u_03a_evBoxOk 6 ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_44 :
    m9t01u_03a_evBoxOk 6 ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_45 :
    m9t01u_03a_evBoxOk 6 ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_46 :
    m9t01u_03a_evBoxOk 6 ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_47 :
    m9t01u_03a_evBoxOk 6 ⟨262, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_48 :
    m9t01u_03a_evBoxOk 6 ⟨263, 264, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_49 :
    m9t01u_03a_evBoxOk 6 ⟨264, 265, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_50 :
    m9t01u_03a_evBoxOk 6 ⟨265, 266, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_51 :
    m9t01u_03a_evBoxOk 6 ⟨266, 267, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_52 :
    m9t01u_03a_evBoxOk 6 ⟨267, 268, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_53 :
    m9t01u_03a_evBoxOk 6 ⟨268, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_54 :
    m9t01u_03a_evBoxOk 6 ⟨269, 270, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_55 :
    m9t01u_03a_evBoxOk 6 ⟨270, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_56 :
    m9t01u_03a_evBoxOk 6 ⟨271, 272, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_57 :
    m9t01u_03a_evBoxOk 6 ⟨272, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_58 :
    m9t01u_03a_evBoxOk 6 ⟨273, 274, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_59 :
    m9t01u_03a_evBoxOk 6 ⟨274, 275, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_60 :
    m9t01u_03a_evBoxOk 6 ⟨275, 276, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_61 :
    m9t01u_03a_evBoxOk 6 ⟨276, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_62 :
    m9t01u_03a_evBoxOk 6 ⟨277, 278, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_63 :
    m9t01u_03a_evBoxOk 6 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_64 :
    m9t01u_03a_evBoxOk 6 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_65 :
    m9t01u_03a_evBoxOk 6 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_66 :
    m9t01u_03a_evBoxOk 6 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_67 :
    m9t01u_03a_evBoxOk 6 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_68 :
    m9t01u_03a_evBoxOk 6 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_69 :
    m9t01u_03a_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_70 :
    m9t01u_03a_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_71 :
    m9t01u_03a_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_72 :
    m9t01u_03a_evBoxOk 6 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_73 :
    m9t01u_03a_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_74 :
    m9t01u_03a_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_75 :
    m9t01u_03a_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_76 :
    m9t01u_03a_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_77 :
    m9t01u_03a_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_78 :
    m9t01u_03a_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_79 :
    m9t01u_03a_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_80 :
    m9t01u_03a_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_81 :
    m9t01u_03a_evBoxOk 6 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_82 :
    m9t01u_03a_evBoxOk 6 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_83 :
    m9t01u_03a_evBoxOk 6 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_84 :
    m9t01u_03a_evBoxOk 6 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_85 :
    m9t01u_03a_evBoxOk 6 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_86 :
    m9t01u_03a_evBoxOk 6 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_87 :
    m9t01u_03a_evBoxOk 6 ⟨302, 303, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_88 :
    m9t01u_03a_evBoxOk 6 ⟨303, 304, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_89 :
    m9t01u_03a_evBoxOk 6 ⟨304, 305, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_90 :
    m9t01u_03a_evBoxOk 6 ⟨305, 306, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_91 :
    m9t01u_03a_evBoxOk 6 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_92 :
    m9t01u_03a_evBoxOk 6 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_93 :
    m9t01u_03a_evBoxOk 6 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_94 :
    m9t01u_03a_evBoxOk 6 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_95 :
    m9t01u_03a_evBoxOk 6 ⟨310, 311, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_96 :
    m9t01u_03a_evBoxOk 6 ⟨311, 312, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_97 :
    m9t01u_03a_evBoxOk 6 ⟨312, 313, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_98 :
    m9t01u_03a_evBoxOk 6 ⟨626, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_99 :
    m9t01u_03a_evBoxOk 6 ⟨627, 628, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_100 :
    m9t01u_03a_evBoxOk 6 ⟨628, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_101 :
    m9t01u_03a_evBoxOk 6 ⟨629, 630, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_102 :
    m9t01u_03a_evBoxOk 6 ⟨630, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_103 :
    m9t01u_03a_evBoxOk 6 ⟨631, 632, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_104 :
    m9t01u_03a_evBoxOk 6 ⟨632, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_105 :
    m9t01u_03a_evBoxOk 6 ⟨633, 634, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_106 :
    m9t01u_03a_evBoxOk 6 ⟨634, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_107 :
    m9t01u_03a_evBoxOk 6 ⟨635, 636, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_108 :
    m9t01u_03a_evBoxOk 6 ⟨636, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_109 :
    m9t01u_03a_evBoxOk 6 ⟨637, 638, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_110 :
    m9t01u_03a_evBoxOk 6 ⟨638, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_111 :
    m9t01u_03a_evBoxOk 6 ⟨639, 640, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_112 :
    m9t01u_03a_evBoxOk 6 ⟨640, 641, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_113 :
    m9t01u_03a_evBoxOk 6 ⟨641, 642, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_114 :
    m9t01u_03a_evBoxOk 6 ⟨642, 643, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_115 :
    m9t01u_03a_evBoxOk 6 ⟨643, 644, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_116 :
    m9t01u_03a_evBoxOk 6 ⟨644, 645, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_117 :
    m9t01u_03a_evBoxOk 6 ⟨645, 646, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_118 :
    m9t01u_03a_evBoxOk 6 ⟨646, 647, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_119 :
    m9t01u_03a_evBoxOk 6 ⟨647, 648, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_120 :
    m9t01u_03a_evBoxOk 6 ⟨648, 649, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_121 :
    m9t01u_03a_evBoxOk 6 ⟨649, 650, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_122 :
    m9t01u_03a_evBoxOk 6 ⟨650, 651, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_123 :
    m9t01u_03a_evBoxOk 6 ⟨651, 652, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_124 :
    m9t01u_03a_evBoxOk 6 ⟨652, 653, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_125 :
    m9t01u_03a_evBoxOk 6 ⟨653, 654, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_126 :
    m9t01u_03a_evBoxOk 6 ⟨654, 655, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_127 :
    m9t01u_03a_evBoxOk 6 ⟨655, 656, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_128 :
    m9t01u_03a_evBoxOk 6 ⟨656, 657, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_129 :
    m9t01u_03a_evBoxOk 6 ⟨657, 658, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_130 :
    m9t01u_03a_evBoxOk 6 ⟨658, 659, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_131 :
    m9t01u_03a_evBoxOk 6 ⟨659, 660, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_132 :
    m9t01u_03a_evBoxOk 6 ⟨660, 661, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_133 :
    m9t01u_03a_evBoxOk 6 ⟨661, 662, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_134 :
    m9t01u_03a_evBoxOk 6 ⟨662, 663, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_135 :
    m9t01u_03a_evBoxOk 6 ⟨663, 664, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_136 :
    m9t01u_03a_evBoxOk 6 ⟨664, 665, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_137 :
    m9t01u_03a_evBoxOk 6 ⟨665, 666, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_138 :
    m9t01u_03a_evBoxOk 6 ⟨666, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_139 :
    m9t01u_03a_evBoxOk 6 ⟨667, 668, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_140 :
    m9t01u_03a_evBoxOk 6 ⟨668, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_141 :
    m9t01u_03a_evBoxOk 6 ⟨669, 670, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_142 :
    m9t01u_03a_evBoxOk 6 ⟨670, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_143 :
    m9t01u_03a_evBoxOk 6 ⟨671, 672, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_144 :
    m9t01u_03a_evBoxOk 6 ⟨672, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_145 :
    m9t01u_03a_evBoxOk 6 ⟨673, 674, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_146 :
    m9t01u_03a_evBoxOk 6 ⟨674, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_147 :
    m9t01u_03a_evBoxOk 6 ⟨675, 676, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_148 :
    m9t01u_03a_evBoxOk 6 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_149 :
    m9t01u_03a_evBoxOk 6 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_150 :
    m9t01u_03a_evBoxOk 6 ⟨339, 340, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_151 :
    m9t01u_03a_evBoxOk 6 ⟨340, 341, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_152 :
    m9t01u_03a_evBoxOk 6 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_153 :
    m9t01u_03a_evBoxOk 6 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_154 :
    m9t01u_03a_evBoxOk 6 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_155 :
    m9t01u_03a_evBoxOk 6 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_156 :
    m9t01u_03a_evBoxOk 6 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_157 :
    m9t01u_03a_evBoxOk 6 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_158 :
    m9t01u_03a_evBoxOk 6 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_159 :
    m9t01u_03a_evBoxOk 6 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_160 :
    m9t01u_03a_evBoxOk 6 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_161 :
    m9t01u_03a_evBoxOk 6 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_162 :
    m9t01u_03a_evBoxOk 6 ⟨351, 352, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_163 :
    m9t01u_03a_evBoxOk 6 ⟨352, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_164 :
    m9t01u_03a_evBoxOk 6 ⟨353, 354, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_165 :
    m9t01u_03a_evBoxOk 6 ⟨354, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_166 :
    m9t01u_03a_evBoxOk 6 ⟨355, 356, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_167 :
    m9t01u_03a_evBoxOk 6 ⟨356, 357, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_168 :
    m9t01u_03a_evBoxOk 6 ⟨357, 358, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_169 :
    m9t01u_03a_evBoxOk 6 ⟨358, 359, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_170 :
    m9t01u_03a_evBoxOk 6 ⟨359, 360, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_171 :
    m9t01u_03a_evBoxOk 6 ⟨360, 361, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_172 :
    m9t01u_03a_evBoxOk 6 ⟨361, 362, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_173 :
    m9t01u_03a_evBoxOk 6 ⟨181, 182, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_174 :
    m9t01u_03a_evBoxOk 6 ⟨182, 183, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_175 :
    m9t01u_03a_evBoxOk 6 ⟨183, 184, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_176 :
    m9t01u_03a_evBoxOk 6 ⟨184, 185, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_177 :
    m9t01u_03a_evBoxOk 6 ⟨185, 186, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_178 :
    m9t01u_03a_evBoxOk 6 ⟨186, 187, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_179 :
    m9t01u_03a_evBoxOk 6 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_180 :
    m9t01u_03a_evBoxOk 6 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_181 :
    m9t01u_03a_evBoxOk 6 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_182 :
    m9t01u_03a_evBoxOk 6 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_183 :
    m9t01u_03a_evBoxOk 6 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_184 :
    m9t01u_03a_evBoxOk 6 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_185 :
    m9t01u_03a_evBoxOk 6 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_186 :
    m9t01u_03a_evBoxOk 6 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_187 :
    m9t01u_03a_evBoxOk 6 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_188 :
    m9t01u_03a_evBoxOk 6 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_189 :
    m9t01u_03a_evBoxOk 6 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_190 :
    m9t01u_03a_evBoxOk 6 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_191 :
    m9t01u_03a_evBoxOk 6 ⟨199, 200, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_192 :
    m9t01u_03a_evBoxOk 6 ⟨200, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_193 :
    m9t01u_03a_evBoxOk 6 ⟨201, 202, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_194 :
    m9t01u_03a_evBoxOk 6 ⟨202, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_195 :
    m9t01u_03a_evBoxOk 6 ⟨203, 204, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_196 :
    m9t01u_03a_evBoxOk 6 ⟨204, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_197 :
    m9t01u_03a_evBoxOk 6 ⟨205, 206, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_198 :
    m9t01u_03a_evBoxOk 6 ⟨103, 104, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_199 :
    m9t01u_03a_evBoxOk 6 ⟨104, 105, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_200 :
    m9t01u_03a_evBoxOk 6 ⟨105, 106, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_201 :
    m9t01u_03a_evBoxOk 6 ⟨106, 107, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_202 :
    m9t01u_03a_evBoxOk 6 ⟨107, 108, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_203 :
    m9t01u_03a_evBoxOk 6 ⟨108, 109, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_204 :
    m9t01u_03a_evBoxOk 6 ⟨109, 110, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_205 :
    m9t01u_03a_evBoxOk 6 ⟨110, 111, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_206 :
    m9t01u_03a_evBoxOk 6 ⟨111, 112, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_207 :
    m9t01u_03a_evBoxOk 6 ⟨112, 113, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_208 :
    m9t01u_03a_evBoxOk 6 ⟨113, 114, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_209 :
    m9t01u_03a_evBoxOk 6 ⟨114, 115, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_210 :
    m9t01u_03a_evBoxOk 6 ⟨115, 116, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_211 :
    m9t01u_03a_evBoxOk 6 ⟨116, 117, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_212 :
    m9t01u_03a_evBoxOk 6 ⟨117, 118, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_213 :
    m9t01u_03a_evBoxOk 6 ⟨118, 119, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_214 :
    m9t01u_03a_evBoxOk 6 ⟨119, 120, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_215 :
    m9t01u_03a_evBoxOk 6 ⟨120, 121, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_216 :
    m9t01u_03a_evBoxOk 6 ⟨121, 122, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_217 :
    m9t01u_03a_evBoxOk 6 ⟨122, 123, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_218 :
    m9t01u_03a_evBoxOk 6 ⟨123, 124, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_219 :
    m9t01u_03a_evBoxOk 6 ⟨124, 125, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_220 :
    m9t01u_03a_evBoxOk 6 ⟨125, 126, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_221 :
    m9t01u_03a_evBoxOk 6 ⟨63, 64, 4, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_222 :
    m9t01u_03a_evBoxOk 6 ⟨64, 65, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_223 :
    m9t01u_03a_evBoxOk 6 ⟨65, 66, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_224 :
    m9t01u_03a_evBoxOk 6 ⟨66, 67, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_225 :
    m9t01u_03a_evBoxOk 6 ⟨67, 68, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_226 :
    m9t01u_03a_evBoxOk 6 ⟨68, 69, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_227 :
    m9t01u_03a_evBoxOk 6 ⟨69, 70, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_228 :
    m9t01u_03a_evBoxOk 6 ⟨70, 71, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_229 :
    m9t01u_03a_evBoxOk 6 ⟨71, 72, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_230 :
    m9t01u_03a_evBoxOk 6 ⟨72, 73, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_231 :
    m9t01u_03a_evBoxOk 6 ⟨73, 74, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_232 :
    m9t01u_03a_evBoxOk 6 ⟨74, 75, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_233 :
    m9t01u_03a_evBoxOk 6 ⟨75, 76, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_234 :
    m9t01u_03a_evBoxOk 6 ⟨76, 77, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_235 :
    m9t01u_03a_evBoxOk 6 ⟨77, 78, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_236 :
    m9t01u_03a_evBoxOk 6 ⟨78, 79, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_237 :
    m9t01u_03a_evBoxOk 6 ⟨79, 80, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_238 :
    m9t01u_03a_evBoxOk 6 ⟨80, 81, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_239 :
    m9t01u_03a_evBoxOk 6 ⟨81, 82, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_240 :
    m9t01u_03a_evBoxOk 6 ⟨82, 83, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_241 :
    m9t01u_03a_evBoxOk 6 ⟨83, 85, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_242 :
    m9t01u_03a_evBoxOk 6 ⟨85, 87, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_243 :
    m9t01u_03a_evBoxOk 6 ⟨87, 89, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_244 :
    m9t01u_03a_evBoxOk 6 ⟨89, 91, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_245 :
    m9t01u_03a_evBoxOk 6 ⟨91, 93, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_246 :
    m9t01u_03a_evBoxOk 6 ⟨93, 95, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_247 :
    m9t01u_03a_evBoxOk 6 ⟨95, 97, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_248 :
    m9t01u_03a_evBoxOk 6 ⟨97, 99, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_249 :
    m9t01u_03a_evBoxOk 6 ⟨99, 101, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_250 :
    m9t01u_03a_evBoxOk 6 ⟨101, 103, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_251 :
    m9t01u_03a_evBoxOk 6 ⟨103, 105, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_252 :
    m9t01u_03a_evBoxOk 6 ⟨105, 107, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_253 :
    m9t01u_03a_evBoxOk 6 ⟨107, 109, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_254 :
    m9t01u_03a_evBoxOk 6 ⟨109, 111, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_255 :
    m9t01u_03a_evBoxOk 6 ⟨111, 113, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_256 :
    m9t01u_03a_evBoxOk 6 ⟨113, 115, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_257 :
    m9t01u_03a_evBoxOk 6 ⟨115, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_258 :
    m9t01u_03a_evBoxOk 6 ⟨117, 119, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_259 :
    m9t01u_03a_evBoxOk 6 ⟨119, 121, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_260 :
    m9t01u_03a_evBoxOk 6 ⟨121, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_261 :
    m9t01u_03a_evBoxOk 6 ⟨123, 127, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_262 :
    m9t01u_03a_evBoxOk 6 ⟨127, 131, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_263 :
    m9t01u_03a_evBoxOk 6 ⟨131, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_264 :
    m9t01u_03a_evBoxOk 6 ⟨135, 139, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_265 :
    m9t01u_03a_evBoxOk 6 ⟨139, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_266 :
    m9t01u_03a_evBoxOk 6 ⟨143, 147, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_267 :
    m9t01u_03a_evBoxOk 6 ⟨147, 151, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_268 :
    m9t01u_03a_evBoxOk 6 ⟨151, 155, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_269 :
    m9t01u_03a_evBoxOk 6 ⟨155, 159, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_270 :
    m9t01u_03a_evBoxOk 6 ⟨159, 163, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_271 :
    m9t01u_03a_evBoxOk 6 ⟨163, 167, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_272 :
    m9t01u_03a_evBoxOk 6 ⟨167, 171, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_273 :
    m9t01u_03a_evBoxOk 6 ⟨171, 175, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_274 :
    m9t01u_03a_evBoxOk 6 ⟨175, 179, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_275 :
    m9t01u_03a_evBoxOk 6 ⟨179, 183, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_276 :
    m9t01u_03a_evBoxOk 6 ⟨183, 187, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_277 :
    m9t01u_03a_evBoxOk 6 ⟨187, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      6 48 1
      275 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      6 48 1
      7 1 (m9t01u_03a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_59 <|
  hr
private theorem m9t01u_03a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      6 48 1
      648 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      6 48 1
      275 32 (m9t01u_03a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_119 <|
  hr
private theorem m9t01u_03a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      6 48 1
      188 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      6 48 1
      648 64 (m9t01u_03a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_179 <|
  hr
private theorem m9t01u_03a_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      6 48 1
      82 4 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      6 48 1
      188 16 (m9t01u_03a_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_239 <|
  hr
private theorem m9t01u_03a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      6 48 1
      82 4 m9t01u_03a_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_ev6_277 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t01u_03a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_m11 m9t01u_03a_m12 m9t01u_03a_m22
      m9t01u_03a_m11Col m9t01u_03a_m12Col m9t01u_03a_m22Col
      m9t01u_03a_hsI m9t01u_03a_hσI m9t01u_03a_heI
      6 48 1
      7 1 m9t01u_03a_ev6_boxes = true :=
  m9t01u_03a_ev6_ok_s0 <|
  m9t01u_03a_ev6_ok_s1 <|
  m9t01u_03a_ev6_ok_s2 <|
  m9t01u_03a_ev6_ok_s3 <|
  m9t01u_03a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
