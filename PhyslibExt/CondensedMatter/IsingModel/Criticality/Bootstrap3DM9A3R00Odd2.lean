/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Core

/-!
# Mixed Odd Chunk 2 for `[0.5155,0.516]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9a3r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a3r_00_od2_0 :
    m9a3r_00_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_1 :
    m9a3r_00_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_2 :
    m9a3r_00_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_3 :
    m9a3r_00_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_4 :
    m9a3r_00_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_5 :
    m9a3r_00_odBoxOk 2
      ⟨54, 55, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_6 :
    m9a3r_00_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_7 :
    m9a3r_00_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_8 :
    m9a3r_00_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_9 :
    m9a3r_00_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_10 :
    m9a3r_00_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_11 :
    m9a3r_00_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_12 :
    m9a3r_00_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_13 :
    m9a3r_00_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_14 :
    m9a3r_00_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_15 :
    m9a3r_00_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_16 :
    m9a3r_00_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_17 :
    m9a3r_00_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_18 :
    m9a3r_00_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_19 :
    m9a3r_00_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_20 :
    m9a3r_00_odBoxOk 2
      ⟨236, 237, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_21 :
    m9a3r_00_odBoxOk 2
      ⟨237, 238, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_22 :
    m9a3r_00_odBoxOk 2
      ⟨238, 239, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_23 :
    m9a3r_00_odBoxOk 2
      ⟨239, 240, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_24 :
    m9a3r_00_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_25 :
    m9a3r_00_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_26 :
    m9a3r_00_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_27 :
    m9a3r_00_odBoxOk 2
      ⟨243, 244, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_28 :
    m9a3r_00_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_29 :
    m9a3r_00_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_30 :
    m9a3r_00_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_31 :
    m9a3r_00_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_32 :
    m9a3r_00_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_33 :
    m9a3r_00_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_34 :
    m9a3r_00_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_35 :
    m9a3r_00_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_36 :
    m9a3r_00_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_37 :
    m9a3r_00_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_38 :
    m9a3r_00_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_39 :
    m9a3r_00_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_40 :
    m9a3r_00_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_41 :
    m9a3r_00_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_42 :
    m9a3r_00_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_43 :
    m9a3r_00_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_44 :
    m9a3r_00_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_45 :
    m9a3r_00_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_46 :
    m9a3r_00_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_47 :
    m9a3r_00_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_48 :
    m9a3r_00_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_49 :
    m9a3r_00_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_50 :
    m9a3r_00_odBoxOk 2
      ⟨266, 267, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_51 :
    m9a3r_00_odBoxOk 2
      ⟨267, 268, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_52 :
    m9a3r_00_odBoxOk 2
      ⟨268, 269, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_53 :
    m9a3r_00_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_54 :
    m9a3r_00_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_55 :
    m9a3r_00_odBoxOk 2
      ⟨271, 272, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_56 :
    m9a3r_00_odBoxOk 2
      ⟨272, 273, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_57 :
    m9a3r_00_odBoxOk 2
      ⟨273, 274, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_58 :
    m9a3r_00_odBoxOk 2
      ⟨274, 275, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_59 :
    m9a3r_00_odBoxOk 2
      ⟨275, 276, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_60 :
    m9a3r_00_odBoxOk 2
      ⟨276, 277, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_61 :
    m9a3r_00_odBoxOk 2
      ⟨277, 278, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_62 :
    m9a3r_00_odBoxOk 2
      ⟨278, 279, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_63 :
    m9a3r_00_odBoxOk 2
      ⟨279, 280, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_64 :
    m9a3r_00_odBoxOk 2
      ⟨280, 281, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_65 :
    m9a3r_00_odBoxOk 2
      ⟨281, 282, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_66 :
    m9a3r_00_odBoxOk 2
      ⟨282, 283, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_67 :
    m9a3r_00_odBoxOk 2
      ⟨283, 284, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_68 :
    m9a3r_00_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_69 :
    m9a3r_00_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_70 :
    m9a3r_00_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_71 :
    m9a3r_00_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_72 :
    m9a3r_00_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_73 :
    m9a3r_00_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_74 :
    m9a3r_00_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_75 :
    m9a3r_00_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_76 :
    m9a3r_00_odBoxOk 2
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_77 :
    m9a3r_00_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_78 :
    m9a3r_00_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_79 :
    m9a3r_00_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_80 :
    m9a3r_00_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_81 :
    m9a3r_00_odBoxOk 2
      ⟨297, 298, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_82 :
    m9a3r_00_odBoxOk 2
      ⟨298, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_83 :
    m9a3r_00_odBoxOk 2
      ⟨299, 300, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_84 :
    m9a3r_00_odBoxOk 2
      ⟨300, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_85 :
    m9a3r_00_odBoxOk 2
      ⟨301, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_86 :
    m9a3r_00_odBoxOk 2
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_87 :
    m9a3r_00_odBoxOk 2
      ⟨305, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_88 :
    m9a3r_00_odBoxOk 2
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_89 :
    m9a3r_00_odBoxOk 2
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_90 :
    m9a3r_00_odBoxOk 2
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_91 :
    m9a3r_00_odBoxOk 2
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_92 :
    m9a3r_00_odBoxOk 2
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_93 :
    m9a3r_00_odBoxOk 2
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_94 :
    m9a3r_00_odBoxOk 2
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_95 :
    m9a3r_00_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_96 :
    m9a3r_00_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_97 :
    m9a3r_00_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_98 :
    m9a3r_00_odBoxOk 2
      ⟨327, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_99 :
    m9a3r_00_odBoxOk 2
      ⟨329, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_100 :
    m9a3r_00_odBoxOk 2
      ⟨331, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_101 :
    m9a3r_00_odBoxOk 2
      ⟨333, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_102 :
    m9a3r_00_odBoxOk 2
      ⟨335, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_103 :
    m9a3r_00_odBoxOk 2
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_104 :
    m9a3r_00_odBoxOk 2
      ⟨339, 341, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_105 :
    m9a3r_00_odBoxOk 2
      ⟨341, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_106 :
    m9a3r_00_odBoxOk 2
      ⟨343, 345, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_107 :
    m9a3r_00_odBoxOk 2
      ⟨345, 347, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_108 :
    m9a3r_00_odBoxOk 2
      ⟨347, 349, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_109 :
    m9a3r_00_odBoxOk 2
      ⟨349, 351, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_110 :
    m9a3r_00_odBoxOk 2
      ⟨351, 353, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_111 :
    m9a3r_00_odBoxOk 2
      ⟨353, 357, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_112 :
    m9a3r_00_odBoxOk 2
      ⟨357, 361, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_113 :
    m9a3r_00_odBoxOk 2
      ⟨361, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_114 :
    m9a3r_00_odBoxOk 2
      ⟨365, 369, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_115 :
    m9a3r_00_odBoxOk 2
      ⟨369, 373, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_116 :
    m9a3r_00_odBoxOk 2
      ⟨373, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_117 :
    m9a3r_00_odBoxOk 2
      ⟨377, 381, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_118 :
    m9a3r_00_odBoxOk 2
      ⟨381, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_119 :
    m9a3r_00_odBoxOk 2
      ⟨385, 389, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_120 :
    m9a3r_00_odBoxOk 2
      ⟨389, 393, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_121 :
    m9a3r_00_odBoxOk 2
      ⟨393, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_122 :
    m9a3r_00_odBoxOk 2
      ⟨397, 401, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_123 :
    m9a3r_00_odBoxOk 2
      ⟨401, 405, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_124 :
    m9a3r_00_odBoxOk 2
      ⟨405, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_125 :
    m9a3r_00_odBoxOk 2
      ⟨409, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_126 :
    m9a3r_00_odBoxOk 2
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_127 :
    m9a3r_00_odBoxOk 2
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_128 :
    m9a3r_00_odBoxOk 2
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_129 :
    m9a3r_00_odBoxOk 2
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_130 :
    m9a3r_00_odBoxOk 2
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_131 :
    m9a3r_00_odBoxOk 2
      ⟨433, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_132 :
    m9a3r_00_odBoxOk 2
      ⟨437, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_133 :
    m9a3r_00_odBoxOk 2
      ⟨441, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_134 :
    m9a3r_00_odBoxOk 2
      ⟨445, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_135 :
    m9a3r_00_odBoxOk 2
      ⟨449, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_136 :
    m9a3r_00_odBoxOk 2
      ⟨453, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_137 :
    m9a3r_00_odBoxOk 2
      ⟨457, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_138 :
    m9a3r_00_odBoxOk 2
      ⟨461, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_139 :
    m9a3r_00_odBoxOk 2
      ⟨465, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_140 :
    m9a3r_00_odBoxOk 2
      ⟨469, 473, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_141 :
    m9a3r_00_odBoxOk 2
      ⟨473, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_142 :
    m9a3r_00_odBoxOk 2
      ⟨477, 481, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_143 :
    m9a3r_00_odBoxOk 2
      ⟨481, 485, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_144 :
    m9a3r_00_odBoxOk 2
      ⟨485, 489, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_145 :
    m9a3r_00_odBoxOk 2
      ⟨489, 493, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_146 :
    m9a3r_00_odBoxOk 2
      ⟨493, 497, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_147 :
    m9a3r_00_odBoxOk 2
      ⟨497, 501, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_148 :
    m9a3r_00_odBoxOk 2
      ⟨501, 505, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_149 :
    m9a3r_00_odBoxOk 2
      ⟨505, 509, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_150 :
    m9a3r_00_odBoxOk 2
      ⟨509, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_151 :
    m9a3r_00_odBoxOk 2
      ⟨513, 517, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_152 :
    m9a3r_00_odBoxOk 2
      ⟨517, 521, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_153 :
    m9a3r_00_odBoxOk 2
      ⟨521, 525, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_154 :
    m9a3r_00_odBoxOk 2
      ⟨525, 533, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_155 :
    m9a3r_00_odBoxOk 2
      ⟨533, 541, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_156 :
    m9a3r_00_odBoxOk 2
      ⟨541, 549, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_157 :
    m9a3r_00_odBoxOk 2
      ⟨549, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_158 :
    m9a3r_00_odBoxOk 2
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_159 :
    m9a3r_00_odBoxOk 2
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_160 :
    m9a3r_00_odBoxOk 2
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_161 :
    m9a3r_00_odBoxOk 2
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_162 :
    m9a3r_00_odBoxOk 2
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_163 :
    m9a3r_00_odBoxOk 2
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_164 :
    m9a3r_00_odBoxOk 2
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_165 :
    m9a3r_00_odBoxOk 2
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_166 :
    m9a3r_00_odBoxOk 2
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_167 :
    m9a3r_00_odBoxOk 2
      ⟨629, 637, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_168 :
    m9a3r_00_odBoxOk 2
      ⟨637, 645, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_169 :
    m9a3r_00_odBoxOk 2
      ⟨645, 653, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_170 :
    m9a3r_00_odBoxOk 2
      ⟨653, 661, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_171 :
    m9a3r_00_odBoxOk 2
      ⟨661, 669, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_172 :
    m9a3r_00_odBoxOk 2
      ⟨669, 677, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_173 :
    m9a3r_00_odBoxOk 2
      ⟨677, 685, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_174 :
    m9a3r_00_odBoxOk 2
      ⟨685, 701, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_175 :
    m9a3r_00_odBoxOk 2
      ⟨701, 717, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_176 :
    m9a3r_00_odBoxOk 2
      ⟨717, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_177 :
    m9a3r_00_odBoxOk 2
      ⟨733, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_178 :
    m9a3r_00_odBoxOk 2
      ⟨749, 765, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_179 :
    m9a3r_00_odBoxOk 2
      ⟨765, 781, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_180 :
    m9a3r_00_odBoxOk 2
      ⟨781, 797, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_181 :
    m9a3r_00_odBoxOk 2
      ⟨797, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_182 :
    m9a3r_00_odBoxOk 2
      ⟨813, 829, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_183 :
    m9a3r_00_odBoxOk 2
      ⟨829, 845, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_184 :
    m9a3r_00_odBoxOk 2
      ⟨845, 861, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_185 :
    m9a3r_00_odBoxOk 2
      ⟨861, 877, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_186 :
    m9a3r_00_odBoxOk 2
      ⟨877, 893, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_187 :
    m9a3r_00_odBoxOk 2
      ⟨893, 909, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_188 :
    m9a3r_00_odBoxOk 2
      ⟨909, 925, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_189 :
    m9a3r_00_odBoxOk 2
      ⟨925, 941, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_190 :
    m9a3r_00_odBoxOk 2
      ⟨941, 957, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_191 :
    m9a3r_00_odBoxOk 2
      ⟨957, 973, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_192 :
    m9a3r_00_odBoxOk 2
      ⟨973, 989, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_193 :
    m9a3r_00_odBoxOk 2
      ⟨989, 1021, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_194 :
    m9a3r_00_odBoxOk 2
      ⟨1021, 1053, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_195 :
    m9a3r_00_odBoxOk 2
      ⟨1053, 1085, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_196 :
    m9a3r_00_odBoxOk 2
      ⟨1085, 1117, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_197 :
    m9a3r_00_odBoxOk 2
      ⟨1117, 1149, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_198 :
    m9a3r_00_odBoxOk 2
      ⟨1149, 1181, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_199 :
    m9a3r_00_odBoxOk 2
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_200 :
    m9a3r_00_odBoxOk 2
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_201 :
    m9a3r_00_odBoxOk 2
      ⟨1245, 1277, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_202 :
    m9a3r_00_odBoxOk 2
      ⟨1277, 1309, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_203 :
    m9a3r_00_odBoxOk 2
      ⟨1309, 1341, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_204 :
    m9a3r_00_odBoxOk 2
      ⟨1341, 1373, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_205 :
    m9a3r_00_odBoxOk 2
      ⟨1373, 1405, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_206 :
    m9a3r_00_odBoxOk 2
      ⟨1405, 1437, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_207 :
    m9a3r_00_odBoxOk 2
      ⟨1437, 1469, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_208 :
    m9a3r_00_odBoxOk 2
      ⟨1469, 1501, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_209 :
    m9a3r_00_odBoxOk 2
      ⟨1501, 1533, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_210 :
    m9a3r_00_odBoxOk 2
      ⟨1533, 1597, 64, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_211 :
    m9a3r_00_odBoxOk 2
      ⟨1597, 1661, 64, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_212 :
    m9a3r_00_odBoxOk 2
      ⟨1661, 1725, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_213 :
    m9a3r_00_odBoxOk 2
      ⟨1725, 1789, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_214 :
    m9a3r_00_odBoxOk 2
      ⟨1789, 1853, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_215 :
    m9a3r_00_odBoxOk 2
      ⟨1853, 1917, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_216 :
    m9a3r_00_odBoxOk 2
      ⟨1917, 1981, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_217 :
    m9a3r_00_odBoxOk 2
      ⟨1981, 2045, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_218 :
    m9a3r_00_odBoxOk 2
      ⟨2045, 2109, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_219 :
    m9a3r_00_odBoxOk 2
      ⟨2109, 2173, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_220 :
    m9a3r_00_odBoxOk 2
      ⟨2173, 2237, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_221 :
    m9a3r_00_odBoxOk 2
      ⟨2237, 2301, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_222 :
    m9a3r_00_odBoxOk 2
      ⟨2301, 2365, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_223 :
    m9a3r_00_odBoxOk 2
      ⟨2365, 2429, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_224 :
    m9a3r_00_odBoxOk 2
      ⟨2429, 2493, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_225 :
    m9a3r_00_odBoxOk 2
      ⟨2493, 2557, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_226 :
    m9a3r_00_odBoxOk 2
      ⟨2557, 2621, 64, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_227 :
    m9a3r_00_odBoxOk 2
      ⟨2621, 2749, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_228 :
    m9a3r_00_odBoxOk 2
      ⟨2749, 2877, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_229 :
    m9a3r_00_odBoxOk 2
      ⟨5754, 5949, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_230 :
    m9a3r_00_odBoxOk 2
      ⟨5949, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 2
      48 1
      276 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 2
      48 1
      3 1 (m9a3r_00_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_59 <|
  hr
private theorem m9a3r_00_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 2
      48 1
      389 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 2
      48 1
      276 64 (m9a3r_00_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_119 <|
  hr
private theorem m9a3r_00_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 2
      48 1
      781 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 2
      48 1
      389 64 (m9a3r_00_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_179 <|
  hr
private theorem m9a3r_00_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 2
      48 1
      781 64 m9a3r_00_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od2_230 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9a3r_00_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 2
      48 1
      3 1 m9a3r_00_od2_boxes = true :=
  m9a3r_00_od2_ok_s0 <|
  m9a3r_00_od2_ok_s1 <|
  m9a3r_00_od2_ok_s2 <|
  m9a3r_00_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
