/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Odd Chunk 2 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_od2_0 :
    sms2_00_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_1 :
    sms2_00_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_2 :
    sms2_00_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_3 :
    sms2_00_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_4 :
    sms2_00_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_5 :
    sms2_00_odBoxOk 2
      ⟨54, 55, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_6 :
    sms2_00_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_7 :
    sms2_00_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_8 :
    sms2_00_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_9 :
    sms2_00_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_10 :
    sms2_00_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_11 :
    sms2_00_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_12 :
    sms2_00_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_13 :
    sms2_00_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_14 :
    sms2_00_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_15 :
    sms2_00_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_16 :
    sms2_00_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_17 :
    sms2_00_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_18 :
    sms2_00_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_19 :
    sms2_00_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_20 :
    sms2_00_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_21 :
    sms2_00_odBoxOk 2
      ⟨237, 238, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_22 :
    sms2_00_odBoxOk 2
      ⟨238, 239, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_23 :
    sms2_00_odBoxOk 2
      ⟨239, 240, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_24 :
    sms2_00_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_25 :
    sms2_00_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_26 :
    sms2_00_odBoxOk 2
      ⟨242, 243, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_27 :
    sms2_00_odBoxOk 2
      ⟨243, 244, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_28 :
    sms2_00_odBoxOk 2
      ⟨244, 245, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_29 :
    sms2_00_odBoxOk 2
      ⟨245, 246, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_30 :
    sms2_00_odBoxOk 2
      ⟨246, 247, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_31 :
    sms2_00_odBoxOk 2
      ⟨247, 248, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_32 :
    sms2_00_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_33 :
    sms2_00_odBoxOk 2
      ⟨249, 250, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_34 :
    sms2_00_odBoxOk 2
      ⟨250, 251, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_35 :
    sms2_00_odBoxOk 2
      ⟨251, 252, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_36 :
    sms2_00_odBoxOk 2
      ⟨252, 253, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_37 :
    sms2_00_odBoxOk 2
      ⟨253, 254, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_38 :
    sms2_00_odBoxOk 2
      ⟨254, 255, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_39 :
    sms2_00_odBoxOk 2
      ⟨255, 256, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_40 :
    sms2_00_odBoxOk 2
      ⟨256, 257, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_41 :
    sms2_00_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_42 :
    sms2_00_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_43 :
    sms2_00_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_44 :
    sms2_00_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_45 :
    sms2_00_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_46 :
    sms2_00_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_47 :
    sms2_00_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_48 :
    sms2_00_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_49 :
    sms2_00_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_50 :
    sms2_00_odBoxOk 2
      ⟨266, 267, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_51 :
    sms2_00_odBoxOk 2
      ⟨267, 268, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_52 :
    sms2_00_odBoxOk 2
      ⟨268, 269, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_53 :
    sms2_00_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_54 :
    sms2_00_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_55 :
    sms2_00_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_56 :
    sms2_00_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_57 :
    sms2_00_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_58 :
    sms2_00_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_59 :
    sms2_00_odBoxOk 2
      ⟨275, 276, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_60 :
    sms2_00_odBoxOk 2
      ⟨276, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_61 :
    sms2_00_odBoxOk 2
      ⟨277, 278, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_62 :
    sms2_00_odBoxOk 2
      ⟨278, 279, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_63 :
    sms2_00_odBoxOk 2
      ⟨279, 280, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_64 :
    sms2_00_odBoxOk 2
      ⟨280, 281, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_65 :
    sms2_00_odBoxOk 2
      ⟨281, 282, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_66 :
    sms2_00_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_67 :
    sms2_00_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_68 :
    sms2_00_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_69 :
    sms2_00_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_70 :
    sms2_00_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_71 :
    sms2_00_odBoxOk 2
      ⟨287, 288, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_72 :
    sms2_00_odBoxOk 2
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_73 :
    sms2_00_odBoxOk 2
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_74 :
    sms2_00_odBoxOk 2
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_75 :
    sms2_00_odBoxOk 2
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_76 :
    sms2_00_odBoxOk 2
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_77 :
    sms2_00_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_78 :
    sms2_00_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_79 :
    sms2_00_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_80 :
    sms2_00_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_81 :
    sms2_00_odBoxOk 2
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_82 :
    sms2_00_odBoxOk 2
      ⟨298, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_83 :
    sms2_00_odBoxOk 2
      ⟨299, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_84 :
    sms2_00_odBoxOk 2
      ⟨301, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_85 :
    sms2_00_odBoxOk 2
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_86 :
    sms2_00_odBoxOk 2
      ⟨305, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_87 :
    sms2_00_odBoxOk 2
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_88 :
    sms2_00_odBoxOk 2
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_89 :
    sms2_00_odBoxOk 2
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_90 :
    sms2_00_odBoxOk 2
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_91 :
    sms2_00_odBoxOk 2
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_92 :
    sms2_00_odBoxOk 2
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_93 :
    sms2_00_odBoxOk 2
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_94 :
    sms2_00_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_95 :
    sms2_00_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_96 :
    sms2_00_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_97 :
    sms2_00_odBoxOk 2
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_98 :
    sms2_00_odBoxOk 2
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_99 :
    sms2_00_odBoxOk 2
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_100 :
    sms2_00_odBoxOk 2
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_101 :
    sms2_00_odBoxOk 2
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_102 :
    sms2_00_odBoxOk 2
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_103 :
    sms2_00_odBoxOk 2
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_104 :
    sms2_00_odBoxOk 2
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_105 :
    sms2_00_odBoxOk 2
      ⟨343, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_106 :
    sms2_00_odBoxOk 2
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_107 :
    sms2_00_odBoxOk 2
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_108 :
    sms2_00_odBoxOk 2
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_109 :
    sms2_00_odBoxOk 2
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_110 :
    sms2_00_odBoxOk 2
      ⟨353, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_111 :
    sms2_00_odBoxOk 2
      ⟨355, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_112 :
    sms2_00_odBoxOk 2
      ⟨357, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_113 :
    sms2_00_odBoxOk 2
      ⟨359, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_114 :
    sms2_00_odBoxOk 2
      ⟨361, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_115 :
    sms2_00_odBoxOk 2
      ⟨363, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_116 :
    sms2_00_odBoxOk 2
      ⟨365, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_117 :
    sms2_00_odBoxOk 2
      ⟨367, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_118 :
    sms2_00_odBoxOk 2
      ⟨369, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_119 :
    sms2_00_odBoxOk 2
      ⟨371, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_120 :
    sms2_00_odBoxOk 2
      ⟨373, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_121 :
    sms2_00_odBoxOk 2
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_122 :
    sms2_00_odBoxOk 2
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_123 :
    sms2_00_odBoxOk 2
      ⟨379, 381, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_124 :
    sms2_00_odBoxOk 2
      ⟨381, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_125 :
    sms2_00_odBoxOk 2
      ⟨383, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_126 :
    sms2_00_odBoxOk 2
      ⟨385, 387, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_127 :
    sms2_00_odBoxOk 2
      ⟨387, 389, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_128 :
    sms2_00_odBoxOk 2
      ⟨389, 391, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_129 :
    sms2_00_odBoxOk 2
      ⟨391, 393, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_130 :
    sms2_00_odBoxOk 2
      ⟨393, 395, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_131 :
    sms2_00_odBoxOk 2
      ⟨395, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_132 :
    sms2_00_odBoxOk 2
      ⟨397, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_133 :
    sms2_00_odBoxOk 2
      ⟨399, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_134 :
    sms2_00_odBoxOk 2
      ⟨401, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_135 :
    sms2_00_odBoxOk 2
      ⟨403, 405, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_136 :
    sms2_00_odBoxOk 2
      ⟨405, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_137 :
    sms2_00_odBoxOk 2
      ⟨407, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_138 :
    sms2_00_odBoxOk 2
      ⟨409, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_139 :
    sms2_00_odBoxOk 2
      ⟨411, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_140 :
    sms2_00_odBoxOk 2
      ⟨413, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_141 :
    sms2_00_odBoxOk 2
      ⟨415, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_142 :
    sms2_00_odBoxOk 2
      ⟨417, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_143 :
    sms2_00_odBoxOk 2
      ⟨419, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_144 :
    sms2_00_odBoxOk 2
      ⟨421, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_145 :
    sms2_00_odBoxOk 2
      ⟨423, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_146 :
    sms2_00_odBoxOk 2
      ⟨425, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_147 :
    sms2_00_odBoxOk 2
      ⟨427, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_148 :
    sms2_00_odBoxOk 2
      ⟨429, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_149 :
    sms2_00_odBoxOk 2
      ⟨431, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_150 :
    sms2_00_odBoxOk 2
      ⟨433, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_151 :
    sms2_00_odBoxOk 2
      ⟨435, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_152 :
    sms2_00_odBoxOk 2
      ⟨437, 441, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_153 :
    sms2_00_odBoxOk 2
      ⟨441, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_154 :
    sms2_00_odBoxOk 2
      ⟨445, 449, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_155 :
    sms2_00_odBoxOk 2
      ⟨449, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_156 :
    sms2_00_odBoxOk 2
      ⟨453, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_157 :
    sms2_00_odBoxOk 2
      ⟨457, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_158 :
    sms2_00_odBoxOk 2
      ⟨461, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_159 :
    sms2_00_odBoxOk 2
      ⟨465, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_160 :
    sms2_00_odBoxOk 2
      ⟨469, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_161 :
    sms2_00_odBoxOk 2
      ⟨473, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_162 :
    sms2_00_odBoxOk 2
      ⟨477, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_163 :
    sms2_00_odBoxOk 2
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_164 :
    sms2_00_odBoxOk 2
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_165 :
    sms2_00_odBoxOk 2
      ⟨489, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_166 :
    sms2_00_odBoxOk 2
      ⟨493, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_167 :
    sms2_00_odBoxOk 2
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_168 :
    sms2_00_odBoxOk 2
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_169 :
    sms2_00_odBoxOk 2
      ⟨505, 509, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_170 :
    sms2_00_odBoxOk 2
      ⟨509, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_171 :
    sms2_00_odBoxOk 2
      ⟨513, 517, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_172 :
    sms2_00_odBoxOk 2
      ⟨517, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_173 :
    sms2_00_odBoxOk 2
      ⟨525, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_174 :
    sms2_00_odBoxOk 2
      ⟨533, 541, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_175 :
    sms2_00_odBoxOk 2
      ⟨541, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_176 :
    sms2_00_odBoxOk 2
      ⟨549, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_177 :
    sms2_00_odBoxOk 2
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_178 :
    sms2_00_odBoxOk 2
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_179 :
    sms2_00_odBoxOk 2
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_180 :
    sms2_00_odBoxOk 2
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_181 :
    sms2_00_odBoxOk 2
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_182 :
    sms2_00_odBoxOk 2
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_183 :
    sms2_00_odBoxOk 2
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_184 :
    sms2_00_odBoxOk 2
      ⟨613, 621, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_185 :
    sms2_00_odBoxOk 2
      ⟨621, 629, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_186 :
    sms2_00_odBoxOk 2
      ⟨629, 637, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_187 :
    sms2_00_odBoxOk 2
      ⟨637, 653, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_188 :
    sms2_00_odBoxOk 2
      ⟨653, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_189 :
    sms2_00_odBoxOk 2
      ⟨669, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_190 :
    sms2_00_odBoxOk 2
      ⟨685, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_191 :
    sms2_00_odBoxOk 2
      ⟨701, 717, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_192 :
    sms2_00_odBoxOk 2
      ⟨717, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_193 :
    sms2_00_odBoxOk 2
      ⟨733, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_194 :
    sms2_00_odBoxOk 2
      ⟨749, 765, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_195 :
    sms2_00_odBoxOk 2
      ⟨765, 781, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_196 :
    sms2_00_odBoxOk 2
      ⟨781, 797, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_197 :
    sms2_00_odBoxOk 2
      ⟨797, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_198 :
    sms2_00_odBoxOk 2
      ⟨813, 829, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_199 :
    sms2_00_odBoxOk 2
      ⟨829, 845, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_200 :
    sms2_00_odBoxOk 2
      ⟨845, 861, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_201 :
    sms2_00_odBoxOk 2
      ⟨861, 877, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_202 :
    sms2_00_odBoxOk 2
      ⟨877, 893, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_203 :
    sms2_00_odBoxOk 2
      ⟨893, 925, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_204 :
    sms2_00_odBoxOk 2
      ⟨925, 957, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_205 :
    sms2_00_odBoxOk 2
      ⟨957, 989, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_206 :
    sms2_00_odBoxOk 2
      ⟨989, 1021, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_207 :
    sms2_00_odBoxOk 2
      ⟨1021, 1053, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_208 :
    sms2_00_odBoxOk 2
      ⟨1053, 1085, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_209 :
    sms2_00_odBoxOk 2
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_210 :
    sms2_00_odBoxOk 2
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_211 :
    sms2_00_odBoxOk 2
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_212 :
    sms2_00_odBoxOk 2
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_213 :
    sms2_00_odBoxOk 2
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_214 :
    sms2_00_odBoxOk 2
      ⟨1245, 1277, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_215 :
    sms2_00_odBoxOk 2
      ⟨1277, 1309, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_216 :
    sms2_00_odBoxOk 2
      ⟨1309, 1341, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_217 :
    sms2_00_odBoxOk 2
      ⟨1341, 1373, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_218 :
    sms2_00_odBoxOk 2
      ⟨1373, 1437, 64, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_219 :
    sms2_00_odBoxOk 2
      ⟨1437, 1501, 64, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_220 :
    sms2_00_odBoxOk 2
      ⟨1501, 1565, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_221 :
    sms2_00_odBoxOk 2
      ⟨1565, 1629, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_222 :
    sms2_00_odBoxOk 2
      ⟨1629, 1693, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_223 :
    sms2_00_odBoxOk 2
      ⟨1693, 1757, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_224 :
    sms2_00_odBoxOk 2
      ⟨1757, 1821, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_225 :
    sms2_00_odBoxOk 2
      ⟨1821, 1885, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_226 :
    sms2_00_odBoxOk 2
      ⟨1885, 1949, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_227 :
    sms2_00_odBoxOk 2
      ⟨1949, 2013, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_228 :
    sms2_00_odBoxOk 2
      ⟨2013, 2077, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_229 :
    sms2_00_odBoxOk 2
      ⟨2077, 2141, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_230 :
    sms2_00_odBoxOk 2
      ⟨2141, 2205, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_231 :
    sms2_00_odBoxOk 2
      ⟨2205, 2269, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_232 :
    sms2_00_odBoxOk 2
      ⟨2269, 2333, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_233 :
    sms2_00_odBoxOk 2
      ⟨2333, 2461, 64, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_234 :
    sms2_00_odBoxOk 2
      ⟨2461, 2589, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_235 :
    sms2_00_odBoxOk 2
      ⟨2589, 2717, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_236 :
    sms2_00_odBoxOk 2
      ⟨2717, 2845, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_237 :
    sms2_00_odBoxOk 2
      ⟨5690, 5917, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_238 :
    sms2_00_odBoxOk 2
      ⟨5917, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 2
      48 1
      276 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 2
      48 1
      3 1 (sms2_00_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_59 <|
  hr
private theorem sms2_00_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 2
      48 1
      373 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 2
      48 1
      276 64 (sms2_00_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_119 <|
  hr
private theorem sms2_00_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 2
      48 1
      581 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 2
      48 1
      373 64 (sms2_00_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_179 <|
  hr
private theorem sms2_00_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 2
      48 1
      581 64 sms2_00_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od2_238 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms2_00_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 2
      48 1
      3 1 sms2_00_od2_boxes = true :=
  sms2_00_od2_ok_s0 <|
  sms2_00_od2_ok_s1 <|
  sms2_00_od2_ok_s2 <|
  sms2_00_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
