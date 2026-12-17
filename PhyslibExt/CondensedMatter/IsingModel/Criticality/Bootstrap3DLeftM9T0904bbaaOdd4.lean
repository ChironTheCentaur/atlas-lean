/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaCore

/-!
# Mixed Odd Chunk 4 for `[0.51675,0.516875]x[1.4,1.40025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t09_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbaa_od4_0 :
    m9t09_04bbaa_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_1 :
    m9t09_04bbaa_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_2 :
    m9t09_04bbaa_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_3 :
    m9t09_04bbaa_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_4 :
    m9t09_04bbaa_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_5 :
    m9t09_04bbaa_odBoxOk 4
      ⟨88, 89, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_6 :
    m9t09_04bbaa_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_7 :
    m9t09_04bbaa_odBoxOk 4
      ⟨90, 91, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_8 :
    m9t09_04bbaa_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_9 :
    m9t09_04bbaa_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_10 :
    m9t09_04bbaa_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_11 :
    m9t09_04bbaa_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_12 :
    m9t09_04bbaa_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_13 :
    m9t09_04bbaa_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_14 :
    m9t09_04bbaa_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_15 :
    m9t09_04bbaa_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_16 :
    m9t09_04bbaa_odBoxOk 4
      ⟨190, 191, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_17 :
    m9t09_04bbaa_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_18 :
    m9t09_04bbaa_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_19 :
    m9t09_04bbaa_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_20 :
    m9t09_04bbaa_odBoxOk 4
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_21 :
    m9t09_04bbaa_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_22 :
    m9t09_04bbaa_odBoxOk 4
      ⟨774, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_23 :
    m9t09_04bbaa_odBoxOk 4
      ⟨775, 776, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_24 :
    m9t09_04bbaa_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_25 :
    m9t09_04bbaa_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_26 :
    m9t09_04bbaa_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_27 :
    m9t09_04bbaa_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_28 :
    m9t09_04bbaa_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_29 :
    m9t09_04bbaa_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_30 :
    m9t09_04bbaa_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_31 :
    m9t09_04bbaa_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_32 :
    m9t09_04bbaa_odBoxOk 4
      ⟨392, 393, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_33 :
    m9t09_04bbaa_odBoxOk 4
      ⟨393, 394, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_34 :
    m9t09_04bbaa_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_35 :
    m9t09_04bbaa_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_36 :
    m9t09_04bbaa_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_37 :
    m9t09_04bbaa_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_38 :
    m9t09_04bbaa_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_39 :
    m9t09_04bbaa_odBoxOk 4
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_40 :
    m9t09_04bbaa_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_41 :
    m9t09_04bbaa_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_42 :
    m9t09_04bbaa_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_43 :
    m9t09_04bbaa_odBoxOk 4
      ⟨204, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_44 :
    m9t09_04bbaa_odBoxOk 4
      ⟨205, 206, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_45 :
    m9t09_04bbaa_odBoxOk 4
      ⟨206, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_46 :
    m9t09_04bbaa_odBoxOk 4
      ⟨207, 209, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_47 :
    m9t09_04bbaa_odBoxOk 4
      ⟨209, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_48 :
    m9t09_04bbaa_odBoxOk 4
      ⟨211, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_49 :
    m9t09_04bbaa_odBoxOk 4
      ⟨213, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_50 :
    m9t09_04bbaa_odBoxOk 4
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_51 :
    m9t09_04bbaa_odBoxOk 4
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_52 :
    m9t09_04bbaa_odBoxOk 4
      ⟨219, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_53 :
    m9t09_04bbaa_odBoxOk 4
      ⟨221, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_54 :
    m9t09_04bbaa_odBoxOk 4
      ⟨223, 225, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_55 :
    m9t09_04bbaa_odBoxOk 4
      ⟨225, 227, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_56 :
    m9t09_04bbaa_odBoxOk 4
      ⟨227, 229, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_57 :
    m9t09_04bbaa_odBoxOk 4
      ⟨229, 231, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_58 :
    m9t09_04bbaa_odBoxOk 4
      ⟨231, 233, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_59 :
    m9t09_04bbaa_odBoxOk 4
      ⟨233, 235, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_60 :
    m9t09_04bbaa_odBoxOk 4
      ⟨235, 237, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_61 :
    m9t09_04bbaa_odBoxOk 4
      ⟨237, 239, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_62 :
    m9t09_04bbaa_odBoxOk 4
      ⟨239, 241, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_63 :
    m9t09_04bbaa_odBoxOk 4
      ⟨241, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_64 :
    m9t09_04bbaa_odBoxOk 4
      ⟨243, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_65 :
    m9t09_04bbaa_odBoxOk 4
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_66 :
    m9t09_04bbaa_odBoxOk 4
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_67 :
    m9t09_04bbaa_odBoxOk 4
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_68 :
    m9t09_04bbaa_odBoxOk 4
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_69 :
    m9t09_04bbaa_odBoxOk 4
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_70 :
    m9t09_04bbaa_odBoxOk 4
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_71 :
    m9t09_04bbaa_odBoxOk 4
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_72 :
    m9t09_04bbaa_odBoxOk 4
      ⟨259, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_73 :
    m9t09_04bbaa_odBoxOk 4
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_74 :
    m9t09_04bbaa_odBoxOk 4
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_75 :
    m9t09_04bbaa_odBoxOk 4
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_76 :
    m9t09_04bbaa_odBoxOk 4
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_77 :
    m9t09_04bbaa_odBoxOk 4
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_78 :
    m9t09_04bbaa_odBoxOk 4
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_79 :
    m9t09_04bbaa_odBoxOk 4
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_80 :
    m9t09_04bbaa_odBoxOk 4
      ⟨275, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_81 :
    m9t09_04bbaa_odBoxOk 4
      ⟨277, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_82 :
    m9t09_04bbaa_odBoxOk 4
      ⟨279, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_83 :
    m9t09_04bbaa_odBoxOk 4
      ⟨281, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_84 :
    m9t09_04bbaa_odBoxOk 4
      ⟨283, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_85 :
    m9t09_04bbaa_odBoxOk 4
      ⟨285, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_86 :
    m9t09_04bbaa_odBoxOk 4
      ⟨287, 289, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_87 :
    m9t09_04bbaa_odBoxOk 4
      ⟨289, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_88 :
    m9t09_04bbaa_odBoxOk 4
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_89 :
    m9t09_04bbaa_odBoxOk 4
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_90 :
    m9t09_04bbaa_odBoxOk 4
      ⟨295, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_91 :
    m9t09_04bbaa_odBoxOk 4
      ⟨297, 299, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_92 :
    m9t09_04bbaa_odBoxOk 4
      ⟨299, 301, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_93 :
    m9t09_04bbaa_odBoxOk 4
      ⟨301, 303, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_94 :
    m9t09_04bbaa_odBoxOk 4
      ⟨303, 304, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_95 :
    m9t09_04bbaa_odBoxOk 4
      ⟨304, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_96 :
    m9t09_04bbaa_odBoxOk 4
      ⟨305, 306, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_97 :
    m9t09_04bbaa_odBoxOk 4
      ⟨306, 307, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_98 :
    m9t09_04bbaa_odBoxOk 4
      ⟨307, 308, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_99 :
    m9t09_04bbaa_odBoxOk 4
      ⟨308, 309, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_100 :
    m9t09_04bbaa_odBoxOk 4
      ⟨309, 310, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_101 :
    m9t09_04bbaa_odBoxOk 4
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_102 :
    m9t09_04bbaa_odBoxOk 4
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_103 :
    m9t09_04bbaa_odBoxOk 4
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_104 :
    m9t09_04bbaa_odBoxOk 4
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_105 :
    m9t09_04bbaa_odBoxOk 4
      ⟨314, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_106 :
    m9t09_04bbaa_odBoxOk 4
      ⟨315, 316, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_107 :
    m9t09_04bbaa_odBoxOk 4
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_108 :
    m9t09_04bbaa_odBoxOk 4
      ⟨159, 160, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_109 :
    m9t09_04bbaa_odBoxOk 4
      ⟨160, 161, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_110 :
    m9t09_04bbaa_odBoxOk 4
      ⟨161, 162, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_111 :
    m9t09_04bbaa_odBoxOk 4
      ⟨162, 163, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_112 :
    m9t09_04bbaa_odBoxOk 4
      ⟨163, 164, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_113 :
    m9t09_04bbaa_odBoxOk 4
      ⟨164, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_114 :
    m9t09_04bbaa_odBoxOk 4
      ⟨165, 166, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_115 :
    m9t09_04bbaa_odBoxOk 4
      ⟨166, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_116 :
    m9t09_04bbaa_odBoxOk 4
      ⟨167, 168, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_117 :
    m9t09_04bbaa_odBoxOk 4
      ⟨168, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_118 :
    m9t09_04bbaa_odBoxOk 4
      ⟨169, 170, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_119 :
    m9t09_04bbaa_odBoxOk 4
      ⟨170, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_120 :
    m9t09_04bbaa_odBoxOk 4
      ⟨171, 173, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_121 :
    m9t09_04bbaa_odBoxOk 4
      ⟨173, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_122 :
    m9t09_04bbaa_odBoxOk 4
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_123 :
    m9t09_04bbaa_odBoxOk 4
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_124 :
    m9t09_04bbaa_odBoxOk 4
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_125 :
    m9t09_04bbaa_odBoxOk 4
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_126 :
    m9t09_04bbaa_odBoxOk 4
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_127 :
    m9t09_04bbaa_odBoxOk 4
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_128 :
    m9t09_04bbaa_odBoxOk 4
      ⟨187, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_129 :
    m9t09_04bbaa_odBoxOk 4
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_130 :
    m9t09_04bbaa_odBoxOk 4
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_131 :
    m9t09_04bbaa_odBoxOk 4
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_132 :
    m9t09_04bbaa_odBoxOk 4
      ⟨195, 197, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_133 :
    m9t09_04bbaa_odBoxOk 4
      ⟨197, 201, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_134 :
    m9t09_04bbaa_odBoxOk 4
      ⟨201, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_135 :
    m9t09_04bbaa_odBoxOk 4
      ⟨205, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_136 :
    m9t09_04bbaa_odBoxOk 4
      ⟨209, 213, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_137 :
    m9t09_04bbaa_odBoxOk 4
      ⟨213, 217, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_138 :
    m9t09_04bbaa_odBoxOk 4
      ⟨217, 221, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_139 :
    m9t09_04bbaa_odBoxOk 4
      ⟨221, 225, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_140 :
    m9t09_04bbaa_odBoxOk 4
      ⟨225, 229, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_141 :
    m9t09_04bbaa_odBoxOk 4
      ⟨229, 233, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_142 :
    m9t09_04bbaa_odBoxOk 4
      ⟨233, 237, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_143 :
    m9t09_04bbaa_odBoxOk 4
      ⟨237, 241, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_144 :
    m9t09_04bbaa_odBoxOk 4
      ⟨241, 245, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_145 :
    m9t09_04bbaa_odBoxOk 4
      ⟨245, 249, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_146 :
    m9t09_04bbaa_odBoxOk 4
      ⟨249, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_147 :
    m9t09_04bbaa_odBoxOk 4
      ⟨253, 261, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_148 :
    m9t09_04bbaa_odBoxOk 4
      ⟨261, 269, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_149 :
    m9t09_04bbaa_odBoxOk 4
      ⟨269, 277, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_150 :
    m9t09_04bbaa_odBoxOk 4
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_151 :
    m9t09_04bbaa_odBoxOk 4
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_152 :
    m9t09_04bbaa_odBoxOk 4
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_153 :
    m9t09_04bbaa_odBoxOk 4
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_154 :
    m9t09_04bbaa_odBoxOk 4
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_155 :
    m9t09_04bbaa_odBoxOk 4
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_156 :
    m9t09_04bbaa_odBoxOk 4
      ⟨325, 333, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_157 :
    m9t09_04bbaa_odBoxOk 4
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_158 :
    m9t09_04bbaa_odBoxOk 4
      ⟨341, 349, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_159 :
    m9t09_04bbaa_odBoxOk 4
      ⟨349, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_160 :
    m9t09_04bbaa_odBoxOk 4
      ⟨357, 365, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_161 :
    m9t09_04bbaa_odBoxOk 4
      ⟨365, 381, 16, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_162 :
    m9t09_04bbaa_odBoxOk 4
      ⟨381, 397, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_163 :
    m9t09_04bbaa_odBoxOk 4
      ⟨397, 413, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_164 :
    m9t09_04bbaa_odBoxOk 4
      ⟨413, 429, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_165 :
    m9t09_04bbaa_odBoxOk 4
      ⟨429, 445, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_166 :
    m9t09_04bbaa_odBoxOk 4
      ⟨445, 461, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_167 :
    m9t09_04bbaa_odBoxOk 4
      ⟨461, 477, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_168 :
    m9t09_04bbaa_odBoxOk 4
      ⟨477, 493, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_169 :
    m9t09_04bbaa_odBoxOk 4
      ⟨493, 509, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_170 :
    m9t09_04bbaa_odBoxOk 4
      ⟨509, 525, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_171 :
    m9t09_04bbaa_odBoxOk 4
      ⟨525, 541, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_172 :
    m9t09_04bbaa_odBoxOk 4
      ⟨541, 557, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_173 :
    m9t09_04bbaa_odBoxOk 4
      ⟨557, 573, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_174 :
    m9t09_04bbaa_odBoxOk 4
      ⟨573, 589, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_175 :
    m9t09_04bbaa_odBoxOk 4
      ⟨589, 605, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_176 :
    m9t09_04bbaa_odBoxOk 4
      ⟨605, 637, 16, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_177 :
    m9t09_04bbaa_odBoxOk 4
      ⟨637, 669, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_178 :
    m9t09_04bbaa_odBoxOk 4
      ⟨669, 701, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_179 :
    m9t09_04bbaa_odBoxOk 4
      ⟨701, 733, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_180 :
    m9t09_04bbaa_odBoxOk 4
      ⟨733, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 4
      48 1
      235 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 4
      48 1
      5 1 (m9t09_04bbaa_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_59 <|
  hr
private theorem m9t09_04bbaa_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 4
      48 1
      171 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 4
      48 1
      235 32 (m9t09_04bbaa_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_119 <|
  hr
private theorem m9t09_04bbaa_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 4
      48 1
      733 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 4
      48 1
      171 16 (m9t09_04bbaa_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_179 <|
  hr
private theorem m9t09_04bbaa_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 4
      48 1
      733 16 m9t09_04bbaa_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od4_180 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04bbaa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 4
      48 1
      5 1 m9t09_04bbaa_od4_boxes = true :=
  m9t09_04bbaa_od4_ok_s0 <|
  m9t09_04bbaa_od4_ok_s1 <|
  m9t09_04bbaa_od4_ok_s2 <|
  m9t09_04bbaa_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
