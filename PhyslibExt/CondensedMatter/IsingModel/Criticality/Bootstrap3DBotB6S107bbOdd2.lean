/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S107bbCore

/-!
# Mixed Odd Chunk 2 for `[0.518225,0.5184]x[1.3935,1.394]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6s1_07bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s1_07bb_od2_0 :
    b6s1_07bb_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_1 :
    b6s1_07bb_odBoxOk 2
      ⟨25, 26, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_2 :
    b6s1_07bb_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_3 :
    b6s1_07bb_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_4 :
    b6s1_07bb_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_5 :
    b6s1_07bb_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_6 :
    b6s1_07bb_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_7 :
    b6s1_07bb_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_8 :
    b6s1_07bb_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_9 :
    b6s1_07bb_odBoxOk 2
      ⟨115, 116, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_10 :
    b6s1_07bb_odBoxOk 2
      ⟨116, 117, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_11 :
    b6s1_07bb_odBoxOk 2
      ⟨117, 118, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_12 :
    b6s1_07bb_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_13 :
    b6s1_07bb_odBoxOk 2
      ⟨119, 120, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_14 :
    b6s1_07bb_odBoxOk 2
      ⟨240, 241, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_15 :
    b6s1_07bb_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_16 :
    b6s1_07bb_odBoxOk 2
      ⟨242, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_17 :
    b6s1_07bb_odBoxOk 2
      ⟨243, 244, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_18 :
    b6s1_07bb_odBoxOk 2
      ⟨244, 245, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_19 :
    b6s1_07bb_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_20 :
    b6s1_07bb_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_21 :
    b6s1_07bb_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_22 :
    b6s1_07bb_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_23 :
    b6s1_07bb_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_24 :
    b6s1_07bb_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_25 :
    b6s1_07bb_odBoxOk 2
      ⟨251, 252, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_26 :
    b6s1_07bb_odBoxOk 2
      ⟨252, 253, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_27 :
    b6s1_07bb_odBoxOk 2
      ⟨253, 254, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_28 :
    b6s1_07bb_odBoxOk 2
      ⟨254, 255, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_29 :
    b6s1_07bb_odBoxOk 2
      ⟨510, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_30 :
    b6s1_07bb_odBoxOk 2
      ⟨511, 512, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_31 :
    b6s1_07bb_odBoxOk 2
      ⟨512, 513, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_32 :
    b6s1_07bb_odBoxOk 2
      ⟨513, 514, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_33 :
    b6s1_07bb_odBoxOk 2
      ⟨514, 515, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_34 :
    b6s1_07bb_odBoxOk 2
      ⟨515, 516, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_35 :
    b6s1_07bb_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_36 :
    b6s1_07bb_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_37 :
    b6s1_07bb_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_38 :
    b6s1_07bb_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_39 :
    b6s1_07bb_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_40 :
    b6s1_07bb_odBoxOk 2
      ⟨521, 522, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_41 :
    b6s1_07bb_odBoxOk 2
      ⟨522, 523, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_42 :
    b6s1_07bb_odBoxOk 2
      ⟨523, 524, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_43 :
    b6s1_07bb_odBoxOk 2
      ⟨524, 525, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_44 :
    b6s1_07bb_odBoxOk 2
      ⟨525, 526, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_45 :
    b6s1_07bb_odBoxOk 2
      ⟨526, 527, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_46 :
    b6s1_07bb_odBoxOk 2
      ⟨527, 528, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_47 :
    b6s1_07bb_odBoxOk 2
      ⟨264, 265, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_48 :
    b6s1_07bb_odBoxOk 2
      ⟨265, 266, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_49 :
    b6s1_07bb_odBoxOk 2
      ⟨266, 267, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_50 :
    b6s1_07bb_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_51 :
    b6s1_07bb_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_52 :
    b6s1_07bb_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_53 :
    b6s1_07bb_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_54 :
    b6s1_07bb_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_55 :
    b6s1_07bb_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_56 :
    b6s1_07bb_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_57 :
    b6s1_07bb_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_58 :
    b6s1_07bb_odBoxOk 2
      ⟨275, 276, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_59 :
    b6s1_07bb_odBoxOk 2
      ⟨276, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_60 :
    b6s1_07bb_odBoxOk 2
      ⟨277, 278, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_61 :
    b6s1_07bb_odBoxOk 2
      ⟨278, 279, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_62 :
    b6s1_07bb_odBoxOk 2
      ⟨279, 280, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_63 :
    b6s1_07bb_odBoxOk 2
      ⟨280, 281, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_64 :
    b6s1_07bb_odBoxOk 2
      ⟨281, 282, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_65 :
    b6s1_07bb_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_66 :
    b6s1_07bb_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_67 :
    b6s1_07bb_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_68 :
    b6s1_07bb_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_69 :
    b6s1_07bb_odBoxOk 2
      ⟨286, 287, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_70 :
    b6s1_07bb_odBoxOk 2
      ⟨287, 288, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_71 :
    b6s1_07bb_odBoxOk 2
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_72 :
    b6s1_07bb_odBoxOk 2
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_73 :
    b6s1_07bb_odBoxOk 2
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_74 :
    b6s1_07bb_odBoxOk 2
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_75 :
    b6s1_07bb_odBoxOk 2
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_76 :
    b6s1_07bb_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_77 :
    b6s1_07bb_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_78 :
    b6s1_07bb_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_79 :
    b6s1_07bb_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_80 :
    b6s1_07bb_odBoxOk 2
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_81 :
    b6s1_07bb_odBoxOk 2
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_82 :
    b6s1_07bb_odBoxOk 2
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_83 :
    b6s1_07bb_odBoxOk 2
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_84 :
    b6s1_07bb_odBoxOk 2
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_85 :
    b6s1_07bb_odBoxOk 2
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_86 :
    b6s1_07bb_odBoxOk 2
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_87 :
    b6s1_07bb_odBoxOk 2
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_88 :
    b6s1_07bb_odBoxOk 2
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_89 :
    b6s1_07bb_odBoxOk 2
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_90 :
    b6s1_07bb_odBoxOk 2
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_91 :
    b6s1_07bb_odBoxOk 2
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_92 :
    b6s1_07bb_odBoxOk 2
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_93 :
    b6s1_07bb_odBoxOk 2
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_94 :
    b6s1_07bb_odBoxOk 2
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_95 :
    b6s1_07bb_odBoxOk 2
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_96 :
    b6s1_07bb_odBoxOk 2
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_97 :
    b6s1_07bb_odBoxOk 2
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_98 :
    b6s1_07bb_odBoxOk 2
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_99 :
    b6s1_07bb_odBoxOk 2
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_100 :
    b6s1_07bb_odBoxOk 2
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_101 :
    b6s1_07bb_odBoxOk 2
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_102 :
    b6s1_07bb_odBoxOk 2
      ⟨319, 320, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_103 :
    b6s1_07bb_odBoxOk 2
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_104 :
    b6s1_07bb_odBoxOk 2
      ⟨321, 322, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_105 :
    b6s1_07bb_odBoxOk 2
      ⟨322, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_106 :
    b6s1_07bb_odBoxOk 2
      ⟨323, 324, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_107 :
    b6s1_07bb_odBoxOk 2
      ⟨324, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_108 :
    b6s1_07bb_odBoxOk 2
      ⟨325, 326, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_109 :
    b6s1_07bb_odBoxOk 2
      ⟨326, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_110 :
    b6s1_07bb_odBoxOk 2
      ⟨327, 328, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_111 :
    b6s1_07bb_odBoxOk 2
      ⟨328, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_112 :
    b6s1_07bb_odBoxOk 2
      ⟨329, 330, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_113 :
    b6s1_07bb_odBoxOk 2
      ⟨330, 331, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_114 :
    b6s1_07bb_odBoxOk 2
      ⟨331, 332, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_115 :
    b6s1_07bb_odBoxOk 2
      ⟨332, 333, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_116 :
    b6s1_07bb_odBoxOk 2
      ⟨333, 334, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_117 :
    b6s1_07bb_odBoxOk 2
      ⟨334, 335, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_118 :
    b6s1_07bb_odBoxOk 2
      ⟨335, 336, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_119 :
    b6s1_07bb_odBoxOk 2
      ⟨336, 337, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_120 :
    b6s1_07bb_odBoxOk 2
      ⟨337, 338, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_121 :
    b6s1_07bb_odBoxOk 2
      ⟨338, 339, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_122 :
    b6s1_07bb_odBoxOk 2
      ⟨339, 340, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_123 :
    b6s1_07bb_odBoxOk 2
      ⟨340, 341, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_124 :
    b6s1_07bb_odBoxOk 2
      ⟨341, 342, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_125 :
    b6s1_07bb_odBoxOk 2
      ⟨342, 343, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_126 :
    b6s1_07bb_odBoxOk 2
      ⟨343, 344, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_127 :
    b6s1_07bb_odBoxOk 2
      ⟨344, 345, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_128 :
    b6s1_07bb_odBoxOk 2
      ⟨345, 346, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_129 :
    b6s1_07bb_odBoxOk 2
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_130 :
    b6s1_07bb_odBoxOk 2
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_131 :
    b6s1_07bb_odBoxOk 2
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_132 :
    b6s1_07bb_odBoxOk 2
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_133 :
    b6s1_07bb_odBoxOk 2
      ⟨350, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_134 :
    b6s1_07bb_odBoxOk 2
      ⟨351, 352, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_135 :
    b6s1_07bb_odBoxOk 2
      ⟨352, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_136 :
    b6s1_07bb_odBoxOk 2
      ⟨353, 354, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_137 :
    b6s1_07bb_odBoxOk 2
      ⟨354, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_138 :
    b6s1_07bb_odBoxOk 2
      ⟨355, 356, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_139 :
    b6s1_07bb_odBoxOk 2
      ⟨356, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_140 :
    b6s1_07bb_odBoxOk 2
      ⟨357, 358, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_141 :
    b6s1_07bb_odBoxOk 2
      ⟨358, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_142 :
    b6s1_07bb_odBoxOk 2
      ⟨359, 360, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_143 :
    b6s1_07bb_odBoxOk 2
      ⟨180, 181, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_144 :
    b6s1_07bb_odBoxOk 2
      ⟨181, 182, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_145 :
    b6s1_07bb_odBoxOk 2
      ⟨182, 183, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_146 :
    b6s1_07bb_odBoxOk 2
      ⟨183, 184, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_147 :
    b6s1_07bb_odBoxOk 2
      ⟨184, 185, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_148 :
    b6s1_07bb_odBoxOk 2
      ⟨185, 186, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_149 :
    b6s1_07bb_odBoxOk 2
      ⟨186, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_150 :
    b6s1_07bb_odBoxOk 2
      ⟨187, 188, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_151 :
    b6s1_07bb_odBoxOk 2
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_152 :
    b6s1_07bb_odBoxOk 2
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_153 :
    b6s1_07bb_odBoxOk 2
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_154 :
    b6s1_07bb_odBoxOk 2
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_155 :
    b6s1_07bb_odBoxOk 2
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_156 :
    b6s1_07bb_odBoxOk 2
      ⟨193, 194, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_157 :
    b6s1_07bb_odBoxOk 2
      ⟨194, 195, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_158 :
    b6s1_07bb_odBoxOk 2
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_159 :
    b6s1_07bb_odBoxOk 2
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_160 :
    b6s1_07bb_odBoxOk 2
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_161 :
    b6s1_07bb_odBoxOk 2
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_162 :
    b6s1_07bb_odBoxOk 2
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_163 :
    b6s1_07bb_odBoxOk 2
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_164 :
    b6s1_07bb_odBoxOk 2
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_165 :
    b6s1_07bb_odBoxOk 2
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_166 :
    b6s1_07bb_odBoxOk 2
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_167 :
    b6s1_07bb_odBoxOk 2
      ⟨204, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_168 :
    b6s1_07bb_odBoxOk 2
      ⟨205, 206, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_169 :
    b6s1_07bb_odBoxOk 2
      ⟨206, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_170 :
    b6s1_07bb_odBoxOk 2
      ⟨207, 208, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_171 :
    b6s1_07bb_odBoxOk 2
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_172 :
    b6s1_07bb_odBoxOk 2
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_173 :
    b6s1_07bb_odBoxOk 2
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_174 :
    b6s1_07bb_odBoxOk 2
      ⟨211, 213, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_175 :
    b6s1_07bb_odBoxOk 2
      ⟨213, 215, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_176 :
    b6s1_07bb_odBoxOk 2
      ⟨215, 217, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_177 :
    b6s1_07bb_odBoxOk 2
      ⟨217, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_178 :
    b6s1_07bb_odBoxOk 2
      ⟨219, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_179 :
    b6s1_07bb_odBoxOk 2
      ⟨221, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_180 :
    b6s1_07bb_odBoxOk 2
      ⟨223, 225, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_181 :
    b6s1_07bb_odBoxOk 2
      ⟨225, 227, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_182 :
    b6s1_07bb_odBoxOk 2
      ⟨227, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_183 :
    b6s1_07bb_odBoxOk 2
      ⟨229, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_184 :
    b6s1_07bb_odBoxOk 2
      ⟨231, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_185 :
    b6s1_07bb_odBoxOk 2
      ⟨233, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_186 :
    b6s1_07bb_odBoxOk 2
      ⟨235, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_187 :
    b6s1_07bb_odBoxOk 2
      ⟨237, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_188 :
    b6s1_07bb_odBoxOk 2
      ⟨239, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_189 :
    b6s1_07bb_odBoxOk 2
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_190 :
    b6s1_07bb_odBoxOk 2
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_191 :
    b6s1_07bb_odBoxOk 2
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_192 :
    b6s1_07bb_odBoxOk 2
      ⟨247, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_193 :
    b6s1_07bb_odBoxOk 2
      ⟨249, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_194 :
    b6s1_07bb_odBoxOk 2
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_195 :
    b6s1_07bb_odBoxOk 2
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_196 :
    b6s1_07bb_odBoxOk 2
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_197 :
    b6s1_07bb_odBoxOk 2
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_198 :
    b6s1_07bb_odBoxOk 2
      ⟨259, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_199 :
    b6s1_07bb_odBoxOk 2
      ⟨261, 265, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_200 :
    b6s1_07bb_odBoxOk 2
      ⟨265, 269, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_201 :
    b6s1_07bb_odBoxOk 2
      ⟨269, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_202 :
    b6s1_07bb_odBoxOk 2
      ⟨273, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_203 :
    b6s1_07bb_odBoxOk 2
      ⟨277, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_204 :
    b6s1_07bb_odBoxOk 2
      ⟨281, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_205 :
    b6s1_07bb_odBoxOk 2
      ⟨285, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_206 :
    b6s1_07bb_odBoxOk 2
      ⟨289, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_207 :
    b6s1_07bb_odBoxOk 2
      ⟨293, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_208 :
    b6s1_07bb_odBoxOk 2
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_209 :
    b6s1_07bb_odBoxOk 2
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_210 :
    b6s1_07bb_odBoxOk 2
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_211 :
    b6s1_07bb_odBoxOk 2
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_212 :
    b6s1_07bb_odBoxOk 2
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_213 :
    b6s1_07bb_odBoxOk 2
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_214 :
    b6s1_07bb_odBoxOk 2
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_215 :
    b6s1_07bb_odBoxOk 2
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_216 :
    b6s1_07bb_odBoxOk 2
      ⟨329, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_217 :
    b6s1_07bb_odBoxOk 2
      ⟨337, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_218 :
    b6s1_07bb_odBoxOk 2
      ⟨345, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_219 :
    b6s1_07bb_odBoxOk 2
      ⟨353, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_220 :
    b6s1_07bb_odBoxOk 2
      ⟨361, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_221 :
    b6s1_07bb_odBoxOk 2
      ⟨369, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_222 :
    b6s1_07bb_odBoxOk 2
      ⟨377, 385, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_223 :
    b6s1_07bb_odBoxOk 2
      ⟨385, 393, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_224 :
    b6s1_07bb_odBoxOk 2
      ⟨393, 401, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_225 :
    b6s1_07bb_odBoxOk 2
      ⟨401, 409, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_226 :
    b6s1_07bb_odBoxOk 2
      ⟨409, 417, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_227 :
    b6s1_07bb_odBoxOk 2
      ⟨417, 425, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_228 :
    b6s1_07bb_odBoxOk 2
      ⟨425, 433, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_229 :
    b6s1_07bb_odBoxOk 2
      ⟨433, 441, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_230 :
    b6s1_07bb_odBoxOk 2
      ⟨441, 457, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_231 :
    b6s1_07bb_odBoxOk 2
      ⟨457, 473, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_232 :
    b6s1_07bb_odBoxOk 2
      ⟨473, 489, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_233 :
    b6s1_07bb_odBoxOk 2
      ⟨489, 505, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_234 :
    b6s1_07bb_odBoxOk 2
      ⟨505, 521, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_235 :
    b6s1_07bb_odBoxOk 2
      ⟨521, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_236 :
    b6s1_07bb_odBoxOk 2
      ⟨537, 553, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_237 :
    b6s1_07bb_odBoxOk 2
      ⟨553, 569, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_238 :
    b6s1_07bb_odBoxOk 2
      ⟨569, 585, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_239 :
    b6s1_07bb_odBoxOk 2
      ⟨585, 601, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_240 :
    b6s1_07bb_odBoxOk 2
      ⟨601, 617, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_241 :
    b6s1_07bb_odBoxOk 2
      ⟨617, 633, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_242 :
    b6s1_07bb_odBoxOk 2
      ⟨633, 649, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_243 :
    b6s1_07bb_odBoxOk 2
      ⟨649, 665, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_244 :
    b6s1_07bb_odBoxOk 2
      ⟨665, 697, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_245 :
    b6s1_07bb_odBoxOk 2
      ⟨697, 729, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_246 :
    b6s1_07bb_odBoxOk 2
      ⟨729, 761, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_247 :
    b6s1_07bb_odBoxOk 2
      ⟨761, 793, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_248 :
    b6s1_07bb_odBoxOk 2
      ⟨793, 825, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_249 :
    b6s1_07bb_odBoxOk 2
      ⟨825, 857, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_250 :
    b6s1_07bb_odBoxOk 2
      ⟨857, 889, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_251 :
    b6s1_07bb_odBoxOk 2
      ⟨889, 921, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_252 :
    b6s1_07bb_odBoxOk 2
      ⟨921, 953, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_253 :
    b6s1_07bb_odBoxOk 2
      ⟨953, 985, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_254 :
    b6s1_07bb_odBoxOk 2
      ⟨985, 1017, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_255 :
    b6s1_07bb_odBoxOk 2
      ⟨1017, 1049, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_256 :
    b6s1_07bb_odBoxOk 2
      ⟨1049, 1081, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_257 :
    b6s1_07bb_odBoxOk 2
      ⟨1081, 1145, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_258 :
    b6s1_07bb_odBoxOk 2
      ⟨1145, 1209, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_259 :
    b6s1_07bb_odBoxOk 2
      ⟨1209, 1273, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_260 :
    b6s1_07bb_odBoxOk 2
      ⟨1273, 1337, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_261 :
    b6s1_07bb_odBoxOk 2
      ⟨1337, 1401, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_262 :
    b6s1_07bb_odBoxOk 2
      ⟨1401, 1465, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_263 :
    b6s1_07bb_odBoxOk 2
      ⟨1465, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 2
      48 1
      277 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 2
      48 1
      3 1 (b6s1_07bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_59 <|
  hr
private theorem b6s1_07bb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 2
      48 1
      337 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 2
      48 1
      277 64 (b6s1_07bb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_119 <|
  hr
private theorem b6s1_07bb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 2
      48 1
      223 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 2
      48 1
      337 64 (b6s1_07bb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_179 <|
  hr
private theorem b6s1_07bb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 2
      48 1
      601 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 2
      48 1
      223 32 (b6s1_07bb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_239 <|
  hr
private theorem b6s1_07bb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 2
      48 1
      601 32 b6s1_07bb_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od2_263 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s1_07bb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 2
      48 1
      3 1 b6s1_07bb_od2_boxes = true :=
  b6s1_07bb_od2_ok_s0 <|
  b6s1_07bb_od2_ok_s1 <|
  b6s1_07bb_od2_ok_s2 <|
  b6s1_07bb_od2_ok_s3 <|
  b6s1_07bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
