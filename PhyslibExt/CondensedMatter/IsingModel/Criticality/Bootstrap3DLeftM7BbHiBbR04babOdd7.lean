/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR04babCore

/-!
# Mixed Odd Chunk 7 for `[0.514813,0.515]x[1.374375,1.375078]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7hbbr_04bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_04bab_od7_0 :
    m7hbbr_04bab_odBoxOk 7
      ⟨256, 257, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_1 :
    m7hbbr_04bab_odBoxOk 7
      ⟨257, 258, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_2 :
    m7hbbr_04bab_odBoxOk 7
      ⟨258, 259, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_3 :
    m7hbbr_04bab_odBoxOk 7
      ⟨259, 260, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_4 :
    m7hbbr_04bab_odBoxOk 7
      ⟨260, 261, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_5 :
    m7hbbr_04bab_odBoxOk 7
      ⟨261, 262, 32, 40, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_6 :
    m7hbbr_04bab_odBoxOk 7
      ⟨262, 263, 32, 40, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_7 :
    m7hbbr_04bab_odBoxOk 7
      ⟨526, 527, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_8 :
    m7hbbr_04bab_odBoxOk 7
      ⟨527, 528, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_9 :
    m7hbbr_04bab_odBoxOk 7
      ⟨528, 529, 64, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_10 :
    m7hbbr_04bab_odBoxOk 7
      ⟨529, 530, 64, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_11 :
    m7hbbr_04bab_odBoxOk 7
      ⟨530, 531, 64, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_12 :
    m7hbbr_04bab_odBoxOk 7
      ⟨531, 532, 64, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_13 :
    m7hbbr_04bab_odBoxOk 7
      ⟨266, 267, 32, 40, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_14 :
    m7hbbr_04bab_odBoxOk 7
      ⟨267, 268, 32, 40, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_15 :
    m7hbbr_04bab_odBoxOk 7
      ⟨268, 269, 32, 40, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_16 :
    m7hbbr_04bab_odBoxOk 7
      ⟨269, 270, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_17 :
    m7hbbr_04bab_odBoxOk 7
      ⟨270, 271, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_18 :
    m7hbbr_04bab_odBoxOk 7
      ⟨271, 272, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_19 :
    m7hbbr_04bab_odBoxOk 7
      ⟨544, 545, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_20 :
    m7hbbr_04bab_odBoxOk 7
      ⟨545, 546, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_21 :
    m7hbbr_04bab_odBoxOk 7
      ⟨273, 274, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_22 :
    m7hbbr_04bab_odBoxOk 7
      ⟨274, 275, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_23 :
    m7hbbr_04bab_odBoxOk 7
      ⟨275, 276, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_24 :
    m7hbbr_04bab_odBoxOk 7
      ⟨276, 277, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_25 :
    m7hbbr_04bab_odBoxOk 7
      ⟨277, 278, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_26 :
    m7hbbr_04bab_odBoxOk 7
      ⟨278, 279, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_27 :
    m7hbbr_04bab_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_28 :
    m7hbbr_04bab_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_29 :
    m7hbbr_04bab_odBoxOk 7
      ⟨281, 282, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_30 :
    m7hbbr_04bab_odBoxOk 7
      ⟨282, 283, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_31 :
    m7hbbr_04bab_odBoxOk 7
      ⟨283, 284, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_32 :
    m7hbbr_04bab_odBoxOk 7
      ⟨284, 285, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_33 :
    m7hbbr_04bab_odBoxOk 7
      ⟨285, 286, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_34 :
    m7hbbr_04bab_odBoxOk 7
      ⟨286, 287, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_35 :
    m7hbbr_04bab_odBoxOk 7
      ⟨287, 288, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_36 :
    m7hbbr_04bab_odBoxOk 7
      ⟨288, 289, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_37 :
    m7hbbr_04bab_odBoxOk 7
      ⟨289, 290, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_38 :
    m7hbbr_04bab_odBoxOk 7
      ⟨290, 291, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_39 :
    m7hbbr_04bab_odBoxOk 7
      ⟨291, 292, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_40 :
    m7hbbr_04bab_odBoxOk 7
      ⟨292, 293, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_41 :
    m7hbbr_04bab_odBoxOk 7
      ⟨293, 294, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_42 :
    m7hbbr_04bab_odBoxOk 7
      ⟨294, 295, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_43 :
    m7hbbr_04bab_odBoxOk 7
      ⟨295, 296, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_44 :
    m7hbbr_04bab_odBoxOk 7
      ⟨296, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_45 :
    m7hbbr_04bab_odBoxOk 7
      ⟨297, 298, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_46 :
    m7hbbr_04bab_odBoxOk 7
      ⟨298, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_47 :
    m7hbbr_04bab_odBoxOk 7
      ⟨299, 300, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_48 :
    m7hbbr_04bab_odBoxOk 7
      ⟨300, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_49 :
    m7hbbr_04bab_odBoxOk 7
      ⟨301, 302, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_50 :
    m7hbbr_04bab_odBoxOk 7
      ⟨151, 152, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_51 :
    m7hbbr_04bab_odBoxOk 7
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_52 :
    m7hbbr_04bab_odBoxOk 7
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_53 :
    m7hbbr_04bab_odBoxOk 7
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_54 :
    m7hbbr_04bab_odBoxOk 7
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_55 :
    m7hbbr_04bab_odBoxOk 7
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_56 :
    m7hbbr_04bab_odBoxOk 7
      ⟨157, 158, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_57 :
    m7hbbr_04bab_odBoxOk 7
      ⟨158, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_58 :
    m7hbbr_04bab_odBoxOk 7
      ⟨159, 160, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_59 :
    m7hbbr_04bab_odBoxOk 7
      ⟨160, 161, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_60 :
    m7hbbr_04bab_odBoxOk 7
      ⟨161, 163, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_61 :
    m7hbbr_04bab_odBoxOk 7
      ⟨163, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_62 :
    m7hbbr_04bab_odBoxOk 7
      ⟨165, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_63 :
    m7hbbr_04bab_odBoxOk 7
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_64 :
    m7hbbr_04bab_odBoxOk 7
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_65 :
    m7hbbr_04bab_odBoxOk 7
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_66 :
    m7hbbr_04bab_odBoxOk 7
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_67 :
    m7hbbr_04bab_odBoxOk 7
      ⟨175, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_68 :
    m7hbbr_04bab_odBoxOk 7
      ⟨177, 179, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_69 :
    m7hbbr_04bab_odBoxOk 7
      ⟨179, 183, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_70 :
    m7hbbr_04bab_odBoxOk 7
      ⟨183, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_71 :
    m7hbbr_04bab_odBoxOk 7
      ⟨187, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_72 :
    m7hbbr_04bab_odBoxOk 7
      ⟨191, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_73 :
    m7hbbr_04bab_odBoxOk 7
      ⟨195, 199, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_74 :
    m7hbbr_04bab_odBoxOk 7
      ⟨199, 203, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_75 :
    m7hbbr_04bab_odBoxOk 7
      ⟨203, 207, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_76 :
    m7hbbr_04bab_odBoxOk 7
      ⟨207, 211, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_77 :
    m7hbbr_04bab_odBoxOk 7
      ⟨211, 215, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_78 :
    m7hbbr_04bab_odBoxOk 7
      ⟨215, 223, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_79 :
    m7hbbr_04bab_odBoxOk 7
      ⟨223, 231, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_80 :
    m7hbbr_04bab_odBoxOk 7
      ⟨231, 239, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_81 :
    m7hbbr_04bab_odBoxOk 7
      ⟨239, 247, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_82 :
    m7hbbr_04bab_odBoxOk 7
      ⟨247, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_83 :
    m7hbbr_04bab_odBoxOk 7
      ⟨255, 263, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_84 :
    m7hbbr_04bab_odBoxOk 7
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_85 :
    m7hbbr_04bab_odBoxOk 7
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_86 :
    m7hbbr_04bab_odBoxOk 7
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_87 :
    m7hbbr_04bab_odBoxOk 7
      ⟨287, 295, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_88 :
    m7hbbr_04bab_odBoxOk 7
      ⟨295, 311, 16, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_89 :
    m7hbbr_04bab_odBoxOk 7
      ⟨311, 327, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_90 :
    m7hbbr_04bab_odBoxOk 7
      ⟨327, 343, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_91 :
    m7hbbr_04bab_odBoxOk 7
      ⟨343, 359, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_92 :
    m7hbbr_04bab_odBoxOk 7
      ⟨359, 375, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_93 :
    m7hbbr_04bab_odBoxOk 7
      ⟨375, 391, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_94 :
    m7hbbr_04bab_odBoxOk 7
      ⟨391, 407, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_95 :
    m7hbbr_04bab_odBoxOk 7
      ⟨407, 423, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_96 :
    m7hbbr_04bab_odBoxOk 7
      ⟨423, 439, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_97 :
    m7hbbr_04bab_odBoxOk 7
      ⟨439, 455, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_98 :
    m7hbbr_04bab_odBoxOk 7
      ⟨455, 487, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_99 :
    m7hbbr_04bab_odBoxOk 7
      ⟨487, 519, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_100 :
    m7hbbr_04bab_odBoxOk 7
      ⟨519, 551, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_101 :
    m7hbbr_04bab_odBoxOk 7
      ⟨551, 583, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_102 :
    m7hbbr_04bab_odBoxOk 7
      ⟨583, 615, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_103 :
    m7hbbr_04bab_odBoxOk 7
      ⟨615, 647, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_104 :
    m7hbbr_04bab_odBoxOk 7
      ⟨647, 679, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_105 :
    m7hbbr_04bab_odBoxOk 7
      ⟨679, 711, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_106 :
    m7hbbr_04bab_odBoxOk 7
      ⟨711, 768, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bab_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bab_pPos m7hbbr_04bab_pNeg m7hbbr_04bab_pPosCol m7hbbr_04bab_pNegCol
      32948 32960 87960 88005 64000 7
      48 1
      161 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bab_pPos m7hbbr_04bab_pNeg m7hbbr_04bab_pPosCol m7hbbr_04bab_pNegCol
      32948 32960 87960 88005 64000 7
      48 1
      8 1 (m7hbbr_04bab_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_59 <|
  hr
private theorem m7hbbr_04bab_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bab_pPos m7hbbr_04bab_pNeg m7hbbr_04bab_pPosCol m7hbbr_04bab_pNegCol
      32948 32960 87960 88005 64000 7
      48 1
      161 16 m7hbbr_04bab_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bab_od7_106 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_04bab_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bab_pPos m7hbbr_04bab_pNeg m7hbbr_04bab_pPosCol m7hbbr_04bab_pNegCol
      32948 32960 87960 88005 64000 7
      48 1
      8 1 m7hbbr_04bab_od7_boxes = true :=
  m7hbbr_04bab_od7_ok_s0 <|
  m7hbbr_04bab_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
