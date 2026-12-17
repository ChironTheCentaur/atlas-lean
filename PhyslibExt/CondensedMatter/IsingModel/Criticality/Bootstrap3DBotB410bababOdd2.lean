/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bababCore

/-!
# Mixed Odd Chunk 2 for `[0.517,0.51735]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b4_10babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10babab_od2_0 :
    b4_10babab_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_1 :
    b4_10babab_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_2 :
    b4_10babab_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_3 :
    b4_10babab_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_4 :
    b4_10babab_odBoxOk 2
      ⟨52, 53, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_5 :
    b4_10babab_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_6 :
    b4_10babab_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_7 :
    b4_10babab_odBoxOk 2
      ⟨108, 109, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_8 :
    b4_10babab_odBoxOk 2
      ⟨109, 110, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_9 :
    b4_10babab_odBoxOk 2
      ⟨110, 111, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_10 :
    b4_10babab_odBoxOk 2
      ⟨111, 112, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_11 :
    b4_10babab_odBoxOk 2
      ⟨224, 225, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_12 :
    b4_10babab_odBoxOk 2
      ⟨225, 226, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_13 :
    b4_10babab_odBoxOk 2
      ⟨226, 227, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_14 :
    b4_10babab_odBoxOk 2
      ⟨227, 228, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_15 :
    b4_10babab_odBoxOk 2
      ⟨228, 229, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_16 :
    b4_10babab_odBoxOk 2
      ⟨229, 230, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_17 :
    b4_10babab_odBoxOk 2
      ⟨230, 231, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_18 :
    b4_10babab_odBoxOk 2
      ⟨231, 232, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_19 :
    b4_10babab_odBoxOk 2
      ⟨232, 233, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_20 :
    b4_10babab_odBoxOk 2
      ⟨233, 234, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_21 :
    b4_10babab_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_22 :
    b4_10babab_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_23 :
    b4_10babab_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_24 :
    b4_10babab_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_25 :
    b4_10babab_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_26 :
    b4_10babab_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_27 :
    b4_10babab_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_28 :
    b4_10babab_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_29 :
    b4_10babab_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_30 :
    b4_10babab_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_31 :
    b4_10babab_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_32 :
    b4_10babab_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_33 :
    b4_10babab_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_34 :
    b4_10babab_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_35 :
    b4_10babab_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_36 :
    b4_10babab_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_37 :
    b4_10babab_odBoxOk 2
      ⟨250, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_38 :
    b4_10babab_odBoxOk 2
      ⟨251, 252, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_39 :
    b4_10babab_odBoxOk 2
      ⟨252, 253, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_40 :
    b4_10babab_odBoxOk 2
      ⟨253, 254, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_41 :
    b4_10babab_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_42 :
    b4_10babab_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_43 :
    b4_10babab_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_44 :
    b4_10babab_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_45 :
    b4_10babab_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_46 :
    b4_10babab_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_47 :
    b4_10babab_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_48 :
    b4_10babab_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_49 :
    b4_10babab_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_50 :
    b4_10babab_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_51 :
    b4_10babab_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_52 :
    b4_10babab_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_53 :
    b4_10babab_odBoxOk 2
      ⟨266, 267, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_54 :
    b4_10babab_odBoxOk 2
      ⟨267, 268, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_55 :
    b4_10babab_odBoxOk 2
      ⟨268, 269, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_56 :
    b4_10babab_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_57 :
    b4_10babab_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_58 :
    b4_10babab_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_59 :
    b4_10babab_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_60 :
    b4_10babab_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_61 :
    b4_10babab_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_62 :
    b4_10babab_odBoxOk 2
      ⟨275, 276, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_63 :
    b4_10babab_odBoxOk 2
      ⟨276, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_64 :
    b4_10babab_odBoxOk 2
      ⟨277, 278, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_65 :
    b4_10babab_odBoxOk 2
      ⟨278, 279, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_66 :
    b4_10babab_odBoxOk 2
      ⟨279, 280, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_67 :
    b4_10babab_odBoxOk 2
      ⟨280, 281, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_68 :
    b4_10babab_odBoxOk 2
      ⟨281, 282, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_69 :
    b4_10babab_odBoxOk 2
      ⟨282, 283, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_70 :
    b4_10babab_odBoxOk 2
      ⟨283, 284, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_71 :
    b4_10babab_odBoxOk 2
      ⟨284, 285, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_72 :
    b4_10babab_odBoxOk 2
      ⟨285, 286, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_73 :
    b4_10babab_odBoxOk 2
      ⟨286, 287, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_74 :
    b4_10babab_odBoxOk 2
      ⟨287, 288, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_75 :
    b4_10babab_odBoxOk 2
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_76 :
    b4_10babab_odBoxOk 2
      ⟨289, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_77 :
    b4_10babab_odBoxOk 2
      ⟨291, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_78 :
    b4_10babab_odBoxOk 2
      ⟨293, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_79 :
    b4_10babab_odBoxOk 2
      ⟨295, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_80 :
    b4_10babab_odBoxOk 2
      ⟨297, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_81 :
    b4_10babab_odBoxOk 2
      ⟨299, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_82 :
    b4_10babab_odBoxOk 2
      ⟨301, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_83 :
    b4_10babab_odBoxOk 2
      ⟨303, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_84 :
    b4_10babab_odBoxOk 2
      ⟨305, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_85 :
    b4_10babab_odBoxOk 2
      ⟨307, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_86 :
    b4_10babab_odBoxOk 2
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_87 :
    b4_10babab_odBoxOk 2
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_88 :
    b4_10babab_odBoxOk 2
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_89 :
    b4_10babab_odBoxOk 2
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_90 :
    b4_10babab_odBoxOk 2
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_91 :
    b4_10babab_odBoxOk 2
      ⟨319, 321, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_92 :
    b4_10babab_odBoxOk 2
      ⟨321, 323, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_93 :
    b4_10babab_odBoxOk 2
      ⟨323, 325, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_94 :
    b4_10babab_odBoxOk 2
      ⟨325, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_95 :
    b4_10babab_odBoxOk 2
      ⟨327, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_96 :
    b4_10babab_odBoxOk 2
      ⟨329, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_97 :
    b4_10babab_odBoxOk 2
      ⟨331, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_98 :
    b4_10babab_odBoxOk 2
      ⟨333, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_99 :
    b4_10babab_odBoxOk 2
      ⟨335, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_100 :
    b4_10babab_odBoxOk 2
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_101 :
    b4_10babab_odBoxOk 2
      ⟨339, 343, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_102 :
    b4_10babab_odBoxOk 2
      ⟨343, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_103 :
    b4_10babab_odBoxOk 2
      ⟨347, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_104 :
    b4_10babab_odBoxOk 2
      ⟨351, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_105 :
    b4_10babab_odBoxOk 2
      ⟨355, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_106 :
    b4_10babab_odBoxOk 2
      ⟨359, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_107 :
    b4_10babab_odBoxOk 2
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_108 :
    b4_10babab_odBoxOk 2
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_109 :
    b4_10babab_odBoxOk 2
      ⟨371, 375, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_110 :
    b4_10babab_odBoxOk 2
      ⟨375, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_111 :
    b4_10babab_odBoxOk 2
      ⟨379, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_112 :
    b4_10babab_odBoxOk 2
      ⟨383, 387, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_113 :
    b4_10babab_odBoxOk 2
      ⟨387, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_114 :
    b4_10babab_odBoxOk 2
      ⟨391, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_115 :
    b4_10babab_odBoxOk 2
      ⟨395, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_116 :
    b4_10babab_odBoxOk 2
      ⟨399, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_117 :
    b4_10babab_odBoxOk 2
      ⟨403, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_118 :
    b4_10babab_odBoxOk 2
      ⟨407, 411, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_119 :
    b4_10babab_odBoxOk 2
      ⟨411, 415, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_120 :
    b4_10babab_odBoxOk 2
      ⟨415, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_121 :
    b4_10babab_odBoxOk 2
      ⟨419, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_122 :
    b4_10babab_odBoxOk 2
      ⟨421, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_123 :
    b4_10babab_odBoxOk 2
      ⟨423, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_124 :
    b4_10babab_odBoxOk 2
      ⟨425, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_125 :
    b4_10babab_odBoxOk 2
      ⟨427, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_126 :
    b4_10babab_odBoxOk 2
      ⟨429, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_127 :
    b4_10babab_odBoxOk 2
      ⟨431, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_128 :
    b4_10babab_odBoxOk 2
      ⟨433, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_129 :
    b4_10babab_odBoxOk 2
      ⟨435, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_130 :
    b4_10babab_odBoxOk 2
      ⟨437, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_131 :
    b4_10babab_odBoxOk 2
      ⟨439, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_132 :
    b4_10babab_odBoxOk 2
      ⟨441, 443, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_133 :
    b4_10babab_odBoxOk 2
      ⟨443, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_134 :
    b4_10babab_odBoxOk 2
      ⟨445, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_135 :
    b4_10babab_odBoxOk 2
      ⟨447, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_136 :
    b4_10babab_odBoxOk 2
      ⟨449, 451, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_137 :
    b4_10babab_odBoxOk 2
      ⟨451, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_138 :
    b4_10babab_odBoxOk 2
      ⟨453, 455, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_139 :
    b4_10babab_odBoxOk 2
      ⟨455, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_140 :
    b4_10babab_odBoxOk 2
      ⟨457, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_141 :
    b4_10babab_odBoxOk 2
      ⟨459, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_142 :
    b4_10babab_odBoxOk 2
      ⟨461, 463, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_143 :
    b4_10babab_odBoxOk 2
      ⟨463, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_144 :
    b4_10babab_odBoxOk 2
      ⟨465, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_145 :
    b4_10babab_odBoxOk 2
      ⟨467, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_146 :
    b4_10babab_odBoxOk 2
      ⟨469, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_147 :
    b4_10babab_odBoxOk 2
      ⟨471, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_148 :
    b4_10babab_odBoxOk 2
      ⟨473, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_149 :
    b4_10babab_odBoxOk 2
      ⟨475, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_150 :
    b4_10babab_odBoxOk 2
      ⟨477, 479, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_151 :
    b4_10babab_odBoxOk 2
      ⟨479, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_152 :
    b4_10babab_odBoxOk 2
      ⟨481, 483, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_153 :
    b4_10babab_odBoxOk 2
      ⟨483, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_154 :
    b4_10babab_odBoxOk 2
      ⟨485, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_155 :
    b4_10babab_odBoxOk 2
      ⟨487, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_156 :
    b4_10babab_odBoxOk 2
      ⟨489, 493, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_157 :
    b4_10babab_odBoxOk 2
      ⟨493, 497, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_158 :
    b4_10babab_odBoxOk 2
      ⟨497, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_159 :
    b4_10babab_odBoxOk 2
      ⟨501, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_160 :
    b4_10babab_odBoxOk 2
      ⟨505, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_161 :
    b4_10babab_odBoxOk 2
      ⟨509, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_162 :
    b4_10babab_odBoxOk 2
      ⟨513, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_163 :
    b4_10babab_odBoxOk 2
      ⟨517, 521, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_164 :
    b4_10babab_odBoxOk 2
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_165 :
    b4_10babab_odBoxOk 2
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_166 :
    b4_10babab_odBoxOk 2
      ⟨529, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_167 :
    b4_10babab_odBoxOk 2
      ⟨533, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_168 :
    b4_10babab_odBoxOk 2
      ⟨537, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_169 :
    b4_10babab_odBoxOk 2
      ⟨541, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_170 :
    b4_10babab_odBoxOk 2
      ⟨545, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_171 :
    b4_10babab_odBoxOk 2
      ⟨549, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_172 :
    b4_10babab_odBoxOk 2
      ⟨553, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_173 :
    b4_10babab_odBoxOk 2
      ⟨557, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_174 :
    b4_10babab_odBoxOk 2
      ⟨561, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_175 :
    b4_10babab_odBoxOk 2
      ⟨569, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_176 :
    b4_10babab_odBoxOk 2
      ⟨577, 585, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_177 :
    b4_10babab_odBoxOk 2
      ⟨585, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_178 :
    b4_10babab_odBoxOk 2
      ⟨593, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_179 :
    b4_10babab_odBoxOk 2
      ⟨601, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_180 :
    b4_10babab_odBoxOk 2
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_181 :
    b4_10babab_odBoxOk 2
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_182 :
    b4_10babab_odBoxOk 2
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_183 :
    b4_10babab_odBoxOk 2
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_184 :
    b4_10babab_odBoxOk 2
      ⟨641, 649, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_185 :
    b4_10babab_odBoxOk 2
      ⟨649, 657, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_186 :
    b4_10babab_odBoxOk 2
      ⟨657, 665, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_187 :
    b4_10babab_odBoxOk 2
      ⟨665, 673, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_188 :
    b4_10babab_odBoxOk 2
      ⟨673, 681, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_189 :
    b4_10babab_odBoxOk 2
      ⟨681, 689, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_190 :
    b4_10babab_odBoxOk 2
      ⟨689, 697, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_191 :
    b4_10babab_odBoxOk 2
      ⟨697, 705, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_192 :
    b4_10babab_odBoxOk 2
      ⟨705, 721, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_193 :
    b4_10babab_odBoxOk 2
      ⟨721, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_194 :
    b4_10babab_odBoxOk 2
      ⟨737, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_195 :
    b4_10babab_odBoxOk 2
      ⟨753, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_196 :
    b4_10babab_odBoxOk 2
      ⟨769, 785, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_197 :
    b4_10babab_odBoxOk 2
      ⟨785, 801, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_198 :
    b4_10babab_odBoxOk 2
      ⟨801, 817, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_199 :
    b4_10babab_odBoxOk 2
      ⟨817, 833, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_200 :
    b4_10babab_odBoxOk 2
      ⟨833, 849, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_201 :
    b4_10babab_odBoxOk 2
      ⟨849, 865, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_202 :
    b4_10babab_odBoxOk 2
      ⟨865, 881, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_203 :
    b4_10babab_odBoxOk 2
      ⟨881, 897, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_204 :
    b4_10babab_odBoxOk 2
      ⟨897, 913, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_205 :
    b4_10babab_odBoxOk 2
      ⟨913, 929, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_206 :
    b4_10babab_odBoxOk 2
      ⟨929, 945, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_207 :
    b4_10babab_odBoxOk 2
      ⟨945, 961, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_208 :
    b4_10babab_odBoxOk 2
      ⟨961, 977, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_209 :
    b4_10babab_odBoxOk 2
      ⟨977, 1009, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_210 :
    b4_10babab_odBoxOk 2
      ⟨1009, 1041, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_211 :
    b4_10babab_odBoxOk 2
      ⟨1041, 1073, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_212 :
    b4_10babab_odBoxOk 2
      ⟨1073, 1105, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_213 :
    b4_10babab_odBoxOk 2
      ⟨1105, 1137, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_214 :
    b4_10babab_odBoxOk 2
      ⟨1137, 1169, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_215 :
    b4_10babab_odBoxOk 2
      ⟨1169, 1201, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_216 :
    b4_10babab_odBoxOk 2
      ⟨1201, 1233, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_217 :
    b4_10babab_odBoxOk 2
      ⟨1233, 1265, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_218 :
    b4_10babab_odBoxOk 2
      ⟨1265, 1297, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_219 :
    b4_10babab_odBoxOk 2
      ⟨1297, 1329, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_220 :
    b4_10babab_odBoxOk 2
      ⟨1329, 1361, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_221 :
    b4_10babab_odBoxOk 2
      ⟨1361, 1393, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_222 :
    b4_10babab_odBoxOk 2
      ⟨1393, 1425, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_223 :
    b4_10babab_odBoxOk 2
      ⟨1425, 1457, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_224 :
    b4_10babab_odBoxOk 2
      ⟨1457, 1489, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_225 :
    b4_10babab_odBoxOk 2
      ⟨1489, 1521, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_226 :
    b4_10babab_odBoxOk 2
      ⟨1521, 1585, 64, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_227 :
    b4_10babab_odBoxOk 2
      ⟨1585, 1649, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_228 :
    b4_10babab_odBoxOk 2
      ⟨1649, 1713, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_229 :
    b4_10babab_odBoxOk 2
      ⟨1713, 1777, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_230 :
    b4_10babab_odBoxOk 2
      ⟨1777, 1841, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_231 :
    b4_10babab_odBoxOk 2
      ⟨1841, 1905, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_232 :
    b4_10babab_odBoxOk 2
      ⟨1905, 1969, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_233 :
    b4_10babab_odBoxOk 2
      ⟨1969, 2033, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_234 :
    b4_10babab_odBoxOk 2
      ⟨2033, 2097, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_235 :
    b4_10babab_odBoxOk 2
      ⟨2097, 2161, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_236 :
    b4_10babab_odBoxOk 2
      ⟨2161, 2225, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_237 :
    b4_10babab_odBoxOk 2
      ⟨2225, 2289, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_238 :
    b4_10babab_odBoxOk 2
      ⟨2289, 2353, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_239 :
    b4_10babab_odBoxOk 2
      ⟨2353, 2417, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_240 :
    b4_10babab_odBoxOk 2
      ⟨2417, 2481, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_241 :
    b4_10babab_odBoxOk 2
      ⟨2481, 2545, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_242 :
    b4_10babab_odBoxOk 2
      ⟨2545, 2673, 64, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_243 :
    b4_10babab_odBoxOk 2
      ⟨2673, 2801, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_244 :
    b4_10babab_odBoxOk 2
      ⟨2801, 2929, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_245 :
    b4_10babab_odBoxOk 2
      ⟨2929, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 2
      48 1
      273 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 2
      48 1
      3 1 (b4_10babab_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_59 <|
  hr
private theorem b4_10babab_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 2
      48 1
      415 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 2
      48 1
      273 64 (b4_10babab_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_119 <|
  hr
private theorem b4_10babab_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 2
      48 1
      609 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 2
      48 1
      415 64 (b4_10babab_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_179 <|
  hr
private theorem b4_10babab_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 2
      48 1
      2417 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 2
      48 1
      609 64 (b4_10babab_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_239 <|
  hr
private theorem b4_10babab_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 2
      48 1
      2417 64 b4_10babab_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od2_245 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10babab_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 2
      48 1
      3 1 b4_10babab_od2_boxes = true :=
  b4_10babab_od2_ok_s0 <|
  b4_10babab_od2_ok_s1 <|
  b4_10babab_od2_ok_s2 <|
  b4_10babab_od2_ok_s3 <|
  b4_10babab_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
