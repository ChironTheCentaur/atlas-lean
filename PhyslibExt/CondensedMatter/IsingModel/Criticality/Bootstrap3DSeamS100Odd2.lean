/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Core

/-!
# Mixed Odd Chunk 2 for `[0.5145,0.515]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `sms1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms1_00_od2_0 :
    sms1_00_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_1 :
    sms1_00_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_2 :
    sms1_00_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_3 :
    sms1_00_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_4 :
    sms1_00_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_5 :
    sms1_00_odBoxOk 2
      ⟨54, 55, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_6 :
    sms1_00_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_7 :
    sms1_00_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_8 :
    sms1_00_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_9 :
    sms1_00_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_10 :
    sms1_00_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_11 :
    sms1_00_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_12 :
    sms1_00_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_13 :
    sms1_00_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_14 :
    sms1_00_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_15 :
    sms1_00_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_16 :
    sms1_00_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_17 :
    sms1_00_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_18 :
    sms1_00_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_19 :
    sms1_00_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_20 :
    sms1_00_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_21 :
    sms1_00_odBoxOk 2
      ⟨237, 238, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_22 :
    sms1_00_odBoxOk 2
      ⟨238, 239, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_23 :
    sms1_00_odBoxOk 2
      ⟨239, 240, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_24 :
    sms1_00_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_25 :
    sms1_00_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_26 :
    sms1_00_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_27 :
    sms1_00_odBoxOk 2
      ⟨243, 244, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_28 :
    sms1_00_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_29 :
    sms1_00_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_30 :
    sms1_00_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_31 :
    sms1_00_odBoxOk 2
      ⟨247, 248, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_32 :
    sms1_00_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_33 :
    sms1_00_odBoxOk 2
      ⟨249, 250, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_34 :
    sms1_00_odBoxOk 2
      ⟨250, 251, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_35 :
    sms1_00_odBoxOk 2
      ⟨251, 252, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_36 :
    sms1_00_odBoxOk 2
      ⟨252, 253, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_37 :
    sms1_00_odBoxOk 2
      ⟨253, 254, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_38 :
    sms1_00_odBoxOk 2
      ⟨254, 255, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_39 :
    sms1_00_odBoxOk 2
      ⟨255, 256, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_40 :
    sms1_00_odBoxOk 2
      ⟨256, 257, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_41 :
    sms1_00_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_42 :
    sms1_00_odBoxOk 2
      ⟨258, 259, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_43 :
    sms1_00_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_44 :
    sms1_00_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_45 :
    sms1_00_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_46 :
    sms1_00_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_47 :
    sms1_00_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_48 :
    sms1_00_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_49 :
    sms1_00_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_50 :
    sms1_00_odBoxOk 2
      ⟨266, 267, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_51 :
    sms1_00_odBoxOk 2
      ⟨267, 268, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_52 :
    sms1_00_odBoxOk 2
      ⟨268, 269, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_53 :
    sms1_00_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_54 :
    sms1_00_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_55 :
    sms1_00_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_56 :
    sms1_00_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_57 :
    sms1_00_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_58 :
    sms1_00_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_59 :
    sms1_00_odBoxOk 2
      ⟨275, 276, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_60 :
    sms1_00_odBoxOk 2
      ⟨276, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_61 :
    sms1_00_odBoxOk 2
      ⟨277, 278, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_62 :
    sms1_00_odBoxOk 2
      ⟨278, 279, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_63 :
    sms1_00_odBoxOk 2
      ⟨279, 280, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_64 :
    sms1_00_odBoxOk 2
      ⟨280, 281, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_65 :
    sms1_00_odBoxOk 2
      ⟨281, 282, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_66 :
    sms1_00_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_67 :
    sms1_00_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_68 :
    sms1_00_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_69 :
    sms1_00_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_70 :
    sms1_00_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_71 :
    sms1_00_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_72 :
    sms1_00_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_73 :
    sms1_00_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_74 :
    sms1_00_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_75 :
    sms1_00_odBoxOk 2
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_76 :
    sms1_00_odBoxOk 2
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_77 :
    sms1_00_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_78 :
    sms1_00_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_79 :
    sms1_00_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_80 :
    sms1_00_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_81 :
    sms1_00_odBoxOk 2
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_82 :
    sms1_00_odBoxOk 2
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_83 :
    sms1_00_odBoxOk 2
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_84 :
    sms1_00_odBoxOk 2
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_85 :
    sms1_00_odBoxOk 2
      ⟨301, 303, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_86 :
    sms1_00_odBoxOk 2
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_87 :
    sms1_00_odBoxOk 2
      ⟨305, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_88 :
    sms1_00_odBoxOk 2
      ⟨307, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_89 :
    sms1_00_odBoxOk 2
      ⟨309, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_90 :
    sms1_00_odBoxOk 2
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_91 :
    sms1_00_odBoxOk 2
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_92 :
    sms1_00_odBoxOk 2
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_93 :
    sms1_00_odBoxOk 2
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_94 :
    sms1_00_odBoxOk 2
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_95 :
    sms1_00_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_96 :
    sms1_00_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_97 :
    sms1_00_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_98 :
    sms1_00_odBoxOk 2
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_99 :
    sms1_00_odBoxOk 2
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_100 :
    sms1_00_odBoxOk 2
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_101 :
    sms1_00_odBoxOk 2
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_102 :
    sms1_00_odBoxOk 2
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_103 :
    sms1_00_odBoxOk 2
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_104 :
    sms1_00_odBoxOk 2
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_105 :
    sms1_00_odBoxOk 2
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_106 :
    sms1_00_odBoxOk 2
      ⟨343, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_107 :
    sms1_00_odBoxOk 2
      ⟨345, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_108 :
    sms1_00_odBoxOk 2
      ⟨347, 349, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_109 :
    sms1_00_odBoxOk 2
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_110 :
    sms1_00_odBoxOk 2
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_111 :
    sms1_00_odBoxOk 2
      ⟨353, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_112 :
    sms1_00_odBoxOk 2
      ⟨355, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_113 :
    sms1_00_odBoxOk 2
      ⟨357, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_114 :
    sms1_00_odBoxOk 2
      ⟨359, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_115 :
    sms1_00_odBoxOk 2
      ⟨361, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_116 :
    sms1_00_odBoxOk 2
      ⟨363, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_117 :
    sms1_00_odBoxOk 2
      ⟨365, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_118 :
    sms1_00_odBoxOk 2
      ⟨367, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_119 :
    sms1_00_odBoxOk 2
      ⟨369, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_120 :
    sms1_00_odBoxOk 2
      ⟨371, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_121 :
    sms1_00_odBoxOk 2
      ⟨373, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_122 :
    sms1_00_odBoxOk 2
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_123 :
    sms1_00_odBoxOk 2
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_124 :
    sms1_00_odBoxOk 2
      ⟨379, 381, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_125 :
    sms1_00_odBoxOk 2
      ⟨381, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_126 :
    sms1_00_odBoxOk 2
      ⟨383, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_127 :
    sms1_00_odBoxOk 2
      ⟨385, 387, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_128 :
    sms1_00_odBoxOk 2
      ⟨387, 389, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_129 :
    sms1_00_odBoxOk 2
      ⟨389, 391, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_130 :
    sms1_00_odBoxOk 2
      ⟨391, 393, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_131 :
    sms1_00_odBoxOk 2
      ⟨393, 395, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_132 :
    sms1_00_odBoxOk 2
      ⟨395, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_133 :
    sms1_00_odBoxOk 2
      ⟨397, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_134 :
    sms1_00_odBoxOk 2
      ⟨399, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_135 :
    sms1_00_odBoxOk 2
      ⟨401, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_136 :
    sms1_00_odBoxOk 2
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_137 :
    sms1_00_odBoxOk 2
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_138 :
    sms1_00_odBoxOk 2
      ⟨407, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_139 :
    sms1_00_odBoxOk 2
      ⟨409, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_140 :
    sms1_00_odBoxOk 2
      ⟨411, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_141 :
    sms1_00_odBoxOk 2
      ⟨413, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_142 :
    sms1_00_odBoxOk 2
      ⟨415, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_143 :
    sms1_00_odBoxOk 2
      ⟨417, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_144 :
    sms1_00_odBoxOk 2
      ⟨419, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_145 :
    sms1_00_odBoxOk 2
      ⟨421, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_146 :
    sms1_00_odBoxOk 2
      ⟨423, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_147 :
    sms1_00_odBoxOk 2
      ⟨425, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_148 :
    sms1_00_odBoxOk 2
      ⟨427, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_149 :
    sms1_00_odBoxOk 2
      ⟨429, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_150 :
    sms1_00_odBoxOk 2
      ⟨431, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_151 :
    sms1_00_odBoxOk 2
      ⟨433, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_152 :
    sms1_00_odBoxOk 2
      ⟨435, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_153 :
    sms1_00_odBoxOk 2
      ⟨437, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_154 :
    sms1_00_odBoxOk 2
      ⟨439, 443, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_155 :
    sms1_00_odBoxOk 2
      ⟨443, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_156 :
    sms1_00_odBoxOk 2
      ⟨447, 451, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_157 :
    sms1_00_odBoxOk 2
      ⟨451, 455, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_158 :
    sms1_00_odBoxOk 2
      ⟨455, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_159 :
    sms1_00_odBoxOk 2
      ⟨459, 463, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_160 :
    sms1_00_odBoxOk 2
      ⟨463, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_161 :
    sms1_00_odBoxOk 2
      ⟨467, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_162 :
    sms1_00_odBoxOk 2
      ⟨471, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_163 :
    sms1_00_odBoxOk 2
      ⟨475, 479, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_164 :
    sms1_00_odBoxOk 2
      ⟨479, 483, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_165 :
    sms1_00_odBoxOk 2
      ⟨483, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_166 :
    sms1_00_odBoxOk 2
      ⟨487, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_167 :
    sms1_00_odBoxOk 2
      ⟨491, 495, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_168 :
    sms1_00_odBoxOk 2
      ⟨495, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_169 :
    sms1_00_odBoxOk 2
      ⟨499, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_170 :
    sms1_00_odBoxOk 2
      ⟨503, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_171 :
    sms1_00_odBoxOk 2
      ⟨507, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_172 :
    sms1_00_odBoxOk 2
      ⟨511, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_173 :
    sms1_00_odBoxOk 2
      ⟨515, 523, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_174 :
    sms1_00_odBoxOk 2
      ⟨523, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_175 :
    sms1_00_odBoxOk 2
      ⟨531, 539, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_176 :
    sms1_00_odBoxOk 2
      ⟨539, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_177 :
    sms1_00_odBoxOk 2
      ⟨547, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_178 :
    sms1_00_odBoxOk 2
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_179 :
    sms1_00_odBoxOk 2
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_180 :
    sms1_00_odBoxOk 2
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_181 :
    sms1_00_odBoxOk 2
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_182 :
    sms1_00_odBoxOk 2
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_183 :
    sms1_00_odBoxOk 2
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_184 :
    sms1_00_odBoxOk 2
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_185 :
    sms1_00_odBoxOk 2
      ⟨611, 619, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_186 :
    sms1_00_odBoxOk 2
      ⟨619, 627, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_187 :
    sms1_00_odBoxOk 2
      ⟨627, 635, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_188 :
    sms1_00_odBoxOk 2
      ⟨635, 643, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_189 :
    sms1_00_odBoxOk 2
      ⟨643, 659, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_190 :
    sms1_00_odBoxOk 2
      ⟨659, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_191 :
    sms1_00_odBoxOk 2
      ⟨675, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_192 :
    sms1_00_odBoxOk 2
      ⟨691, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_193 :
    sms1_00_odBoxOk 2
      ⟨707, 723, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_194 :
    sms1_00_odBoxOk 2
      ⟨723, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_195 :
    sms1_00_odBoxOk 2
      ⟨739, 755, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_196 :
    sms1_00_odBoxOk 2
      ⟨755, 771, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_197 :
    sms1_00_odBoxOk 2
      ⟨771, 787, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_198 :
    sms1_00_odBoxOk 2
      ⟨787, 803, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_199 :
    sms1_00_odBoxOk 2
      ⟨803, 819, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_200 :
    sms1_00_odBoxOk 2
      ⟨819, 835, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_201 :
    sms1_00_odBoxOk 2
      ⟨835, 851, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_202 :
    sms1_00_odBoxOk 2
      ⟨851, 867, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_203 :
    sms1_00_odBoxOk 2
      ⟨867, 883, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_204 :
    sms1_00_odBoxOk 2
      ⟨883, 915, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_205 :
    sms1_00_odBoxOk 2
      ⟨915, 947, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_206 :
    sms1_00_odBoxOk 2
      ⟨947, 979, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_207 :
    sms1_00_odBoxOk 2
      ⟨979, 1011, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_208 :
    sms1_00_odBoxOk 2
      ⟨1011, 1043, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_209 :
    sms1_00_odBoxOk 2
      ⟨1043, 1075, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_210 :
    sms1_00_odBoxOk 2
      ⟨1075, 1107, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_211 :
    sms1_00_odBoxOk 2
      ⟨1107, 1139, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_212 :
    sms1_00_odBoxOk 2
      ⟨1139, 1171, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_213 :
    sms1_00_odBoxOk 2
      ⟨1171, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_214 :
    sms1_00_odBoxOk 2
      ⟨1203, 1235, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_215 :
    sms1_00_odBoxOk 2
      ⟨1235, 1267, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_216 :
    sms1_00_odBoxOk 2
      ⟨1267, 1299, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_217 :
    sms1_00_odBoxOk 2
      ⟨1299, 1331, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_218 :
    sms1_00_odBoxOk 2
      ⟨1331, 1363, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_219 :
    sms1_00_odBoxOk 2
      ⟨1363, 1395, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_220 :
    sms1_00_odBoxOk 2
      ⟨1395, 1459, 64, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_221 :
    sms1_00_odBoxOk 2
      ⟨1459, 1523, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_222 :
    sms1_00_odBoxOk 2
      ⟨1523, 1587, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_223 :
    sms1_00_odBoxOk 2
      ⟨1587, 1651, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_224 :
    sms1_00_odBoxOk 2
      ⟨1651, 1715, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_225 :
    sms1_00_odBoxOk 2
      ⟨1715, 1779, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_226 :
    sms1_00_odBoxOk 2
      ⟨1779, 1843, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_227 :
    sms1_00_odBoxOk 2
      ⟨1843, 1907, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_228 :
    sms1_00_odBoxOk 2
      ⟨1907, 1971, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_229 :
    sms1_00_odBoxOk 2
      ⟨1971, 2035, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_230 :
    sms1_00_odBoxOk 2
      ⟨2035, 2099, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_231 :
    sms1_00_odBoxOk 2
      ⟨2099, 2163, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_232 :
    sms1_00_odBoxOk 2
      ⟨2163, 2227, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_233 :
    sms1_00_odBoxOk 2
      ⟨2227, 2291, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_234 :
    sms1_00_odBoxOk 2
      ⟨2291, 2355, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_235 :
    sms1_00_odBoxOk 2
      ⟨2355, 2483, 64, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_236 :
    sms1_00_odBoxOk 2
      ⟨2483, 2611, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_237 :
    sms1_00_odBoxOk 2
      ⟨2611, 2739, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_238 :
    sms1_00_odBoxOk 2
      ⟨2739, 2867, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_239 :
    sms1_00_odBoxOk 2
      ⟨5734, 5939, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_240 :
    sms1_00_odBoxOk 2
      ⟨5939, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 2
      48 1
      276 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 2
      48 1
      3 1 (sms1_00_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_59 <|
  hr
private theorem sms1_00_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 2
      48 1
      371 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 2
      48 1
      276 64 (sms1_00_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_119 <|
  hr
private theorem sms1_00_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 2
      48 1
      571 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 2
      48 1
      371 64 (sms1_00_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_179 <|
  hr
private theorem sms1_00_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 2
      48 1
      5939 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 2
      48 1
      571 64 (sms1_00_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_239 <|
  hr
private theorem sms1_00_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 2
      48 1
      5939 128 sms1_00_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od2_240 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms1_00_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 2
      48 1
      3 1 sms1_00_od2_boxes = true :=
  sms1_00_od2_ok_s0 <|
  sms1_00_od2_ok_s1 <|
  sms1_00_od2_ok_s2 <|
  sms1_00_od2_ok_s3 <|
  sms1_00_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
