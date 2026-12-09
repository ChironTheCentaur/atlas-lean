/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo07abbCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.515]x[1.339687,1.340625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7bblo_07abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_07abb_od2_0 :
    m7bblo_07abb_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_1 :
    m7bblo_07abb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_2 :
    m7bblo_07abb_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_3 :
    m7bblo_07abb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_4 :
    m7bblo_07abb_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_5 :
    m7bblo_07abb_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_6 :
    m7bblo_07abb_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_7 :
    m7bblo_07abb_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_8 :
    m7bblo_07abb_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_9 :
    m7bblo_07abb_odBoxOk 2
      ⟨225, 226, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_10 :
    m7bblo_07abb_odBoxOk 2
      ⟨226, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_11 :
    m7bblo_07abb_odBoxOk 2
      ⟨227, 228, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_12 :
    m7bblo_07abb_odBoxOk 2
      ⟨228, 229, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_13 :
    m7bblo_07abb_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_14 :
    m7bblo_07abb_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_15 :
    m7bblo_07abb_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_16 :
    m7bblo_07abb_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_17 :
    m7bblo_07abb_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_18 :
    m7bblo_07abb_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_19 :
    m7bblo_07abb_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_20 :
    m7bblo_07abb_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_21 :
    m7bblo_07abb_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_22 :
    m7bblo_07abb_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_23 :
    m7bblo_07abb_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_24 :
    m7bblo_07abb_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_25 :
    m7bblo_07abb_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_26 :
    m7bblo_07abb_odBoxOk 2
      ⟨242, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_27 :
    m7bblo_07abb_odBoxOk 2
      ⟨243, 244, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_28 :
    m7bblo_07abb_odBoxOk 2
      ⟨244, 245, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_29 :
    m7bblo_07abb_odBoxOk 2
      ⟨245, 246, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_30 :
    m7bblo_07abb_odBoxOk 2
      ⟨123, 124, 32, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_31 :
    m7bblo_07abb_odBoxOk 2
      ⟨124, 125, 32, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_32 :
    m7bblo_07abb_odBoxOk 2
      ⟨125, 126, 32, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_33 :
    m7bblo_07abb_odBoxOk 2
      ⟨252, 253, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_34 :
    m7bblo_07abb_odBoxOk 2
      ⟨253, 254, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_35 :
    m7bblo_07abb_odBoxOk 2
      ⟨254, 255, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_36 :
    m7bblo_07abb_odBoxOk 2
      ⟨255, 256, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_37 :
    m7bblo_07abb_odBoxOk 2
      ⟨256, 257, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_38 :
    m7bblo_07abb_odBoxOk 2
      ⟨257, 258, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_39 :
    m7bblo_07abb_odBoxOk 2
      ⟨258, 259, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_40 :
    m7bblo_07abb_odBoxOk 2
      ⟨259, 260, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_41 :
    m7bblo_07abb_odBoxOk 2
      ⟨260, 261, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_42 :
    m7bblo_07abb_odBoxOk 2
      ⟨261, 262, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_43 :
    m7bblo_07abb_odBoxOk 2
      ⟨262, 263, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_44 :
    m7bblo_07abb_odBoxOk 2
      ⟨263, 264, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_45 :
    m7bblo_07abb_odBoxOk 2
      ⟨264, 265, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_46 :
    m7bblo_07abb_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_47 :
    m7bblo_07abb_odBoxOk 2
      ⟨266, 267, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_48 :
    m7bblo_07abb_odBoxOk 2
      ⟨267, 268, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_49 :
    m7bblo_07abb_odBoxOk 2
      ⟨268, 269, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_50 :
    m7bblo_07abb_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_51 :
    m7bblo_07abb_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_52 :
    m7bblo_07abb_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_53 :
    m7bblo_07abb_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_54 :
    m7bblo_07abb_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_55 :
    m7bblo_07abb_odBoxOk 2
      ⟨274, 275, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_56 :
    m7bblo_07abb_odBoxOk 2
      ⟨275, 276, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_57 :
    m7bblo_07abb_odBoxOk 2
      ⟨276, 277, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_58 :
    m7bblo_07abb_odBoxOk 2
      ⟨277, 278, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_59 :
    m7bblo_07abb_odBoxOk 2
      ⟨278, 279, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_60 :
    m7bblo_07abb_odBoxOk 2
      ⟨279, 280, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_61 :
    m7bblo_07abb_odBoxOk 2
      ⟨280, 281, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_62 :
    m7bblo_07abb_odBoxOk 2
      ⟨562, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_63 :
    m7bblo_07abb_odBoxOk 2
      ⟨563, 564, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_64 :
    m7bblo_07abb_odBoxOk 2
      ⟨564, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_65 :
    m7bblo_07abb_odBoxOk 2
      ⟨565, 566, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_66 :
    m7bblo_07abb_odBoxOk 2
      ⟨566, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_67 :
    m7bblo_07abb_odBoxOk 2
      ⟨567, 569, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_68 :
    m7bblo_07abb_odBoxOk 2
      ⟨569, 571, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_69 :
    m7bblo_07abb_odBoxOk 2
      ⟨571, 573, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_70 :
    m7bblo_07abb_odBoxOk 2
      ⟨573, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_71 :
    m7bblo_07abb_odBoxOk 2
      ⟨575, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_72 :
    m7bblo_07abb_odBoxOk 2
      ⟨577, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_73 :
    m7bblo_07abb_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_74 :
    m7bblo_07abb_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_75 :
    m7bblo_07abb_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_76 :
    m7bblo_07abb_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_77 :
    m7bblo_07abb_odBoxOk 2
      ⟨587, 589, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_78 :
    m7bblo_07abb_odBoxOk 2
      ⟨589, 591, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_79 :
    m7bblo_07abb_odBoxOk 2
      ⟨591, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_80 :
    m7bblo_07abb_odBoxOk 2
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_81 :
    m7bblo_07abb_odBoxOk 2
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_82 :
    m7bblo_07abb_odBoxOk 2
      ⟨597, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_83 :
    m7bblo_07abb_odBoxOk 2
      ⟨601, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_84 :
    m7bblo_07abb_odBoxOk 2
      ⟨605, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_85 :
    m7bblo_07abb_odBoxOk 2
      ⟨609, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_86 :
    m7bblo_07abb_odBoxOk 2
      ⟨613, 617, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_87 :
    m7bblo_07abb_odBoxOk 2
      ⟨617, 621, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_88 :
    m7bblo_07abb_odBoxOk 2
      ⟨621, 625, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_89 :
    m7bblo_07abb_odBoxOk 2
      ⟨625, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_90 :
    m7bblo_07abb_odBoxOk 2
      ⟨629, 633, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_91 :
    m7bblo_07abb_odBoxOk 2
      ⟨633, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_92 :
    m7bblo_07abb_odBoxOk 2
      ⟨637, 641, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_93 :
    m7bblo_07abb_odBoxOk 2
      ⟨641, 645, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_94 :
    m7bblo_07abb_odBoxOk 2
      ⟨645, 649, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_95 :
    m7bblo_07abb_odBoxOk 2
      ⟨649, 653, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_96 :
    m7bblo_07abb_odBoxOk 2
      ⟨653, 661, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_97 :
    m7bblo_07abb_odBoxOk 2
      ⟨661, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_98 :
    m7bblo_07abb_odBoxOk 2
      ⟨669, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_99 :
    m7bblo_07abb_odBoxOk 2
      ⟨677, 685, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_100 :
    m7bblo_07abb_odBoxOk 2
      ⟨685, 693, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_101 :
    m7bblo_07abb_odBoxOk 2
      ⟨693, 701, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_102 :
    m7bblo_07abb_odBoxOk 2
      ⟨701, 709, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_103 :
    m7bblo_07abb_odBoxOk 2
      ⟨709, 717, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_104 :
    m7bblo_07abb_odBoxOk 2
      ⟨717, 725, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_105 :
    m7bblo_07abb_odBoxOk 2
      ⟨725, 733, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_106 :
    m7bblo_07abb_odBoxOk 2
      ⟨733, 741, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_107 :
    m7bblo_07abb_odBoxOk 2
      ⟨741, 749, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_108 :
    m7bblo_07abb_odBoxOk 2
      ⟨749, 757, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_109 :
    m7bblo_07abb_odBoxOk 2
      ⟨757, 765, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_110 :
    m7bblo_07abb_odBoxOk 2
      ⟨765, 773, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_111 :
    m7bblo_07abb_odBoxOk 2
      ⟨773, 781, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_112 :
    m7bblo_07abb_odBoxOk 2
      ⟨781, 789, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_113 :
    m7bblo_07abb_odBoxOk 2
      ⟨789, 797, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_114 :
    m7bblo_07abb_odBoxOk 2
      ⟨797, 805, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_115 :
    m7bblo_07abb_odBoxOk 2
      ⟨805, 813, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_116 :
    m7bblo_07abb_odBoxOk 2
      ⟨813, 821, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_117 :
    m7bblo_07abb_odBoxOk 2
      ⟨821, 829, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_118 :
    m7bblo_07abb_odBoxOk 2
      ⟨829, 837, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_119 :
    m7bblo_07abb_odBoxOk 2
      ⟨837, 845, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_120 :
    m7bblo_07abb_odBoxOk 2
      ⟨845, 853, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_121 :
    m7bblo_07abb_odBoxOk 2
      ⟨853, 861, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_122 :
    m7bblo_07abb_odBoxOk 2
      ⟨861, 869, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_123 :
    m7bblo_07abb_odBoxOk 2
      ⟨869, 885, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_124 :
    m7bblo_07abb_odBoxOk 2
      ⟨885, 901, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_125 :
    m7bblo_07abb_odBoxOk 2
      ⟨901, 917, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_126 :
    m7bblo_07abb_odBoxOk 2
      ⟨917, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_127 :
    m7bblo_07abb_odBoxOk 2
      ⟨933, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_128 :
    m7bblo_07abb_odBoxOk 2
      ⟨949, 965, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_129 :
    m7bblo_07abb_odBoxOk 2
      ⟨965, 981, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_130 :
    m7bblo_07abb_odBoxOk 2
      ⟨981, 997, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_131 :
    m7bblo_07abb_odBoxOk 2
      ⟨997, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_132 :
    m7bblo_07abb_odBoxOk 2
      ⟨1013, 1029, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_133 :
    m7bblo_07abb_odBoxOk 2
      ⟨1029, 1045, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_134 :
    m7bblo_07abb_odBoxOk 2
      ⟨1045, 1061, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_135 :
    m7bblo_07abb_odBoxOk 2
      ⟨1061, 1077, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_136 :
    m7bblo_07abb_odBoxOk 2
      ⟨1077, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_137 :
    m7bblo_07abb_odBoxOk 2
      ⟨1093, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_138 :
    m7bblo_07abb_odBoxOk 2
      ⟨1109, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_139 :
    m7bblo_07abb_odBoxOk 2
      ⟨1125, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_140 :
    m7bblo_07abb_odBoxOk 2
      ⟨1141, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_141 :
    m7bblo_07abb_odBoxOk 2
      ⟨1157, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_142 :
    m7bblo_07abb_odBoxOk 2
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_143 :
    m7bblo_07abb_odBoxOk 2
      ⟨1189, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_144 :
    m7bblo_07abb_odBoxOk 2
      ⟨1205, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_145 :
    m7bblo_07abb_odBoxOk 2
      ⟨1221, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_146 :
    m7bblo_07abb_odBoxOk 2
      ⟨1237, 1253, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_147 :
    m7bblo_07abb_odBoxOk 2
      ⟨1253, 1269, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_148 :
    m7bblo_07abb_odBoxOk 2
      ⟨1269, 1285, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_149 :
    m7bblo_07abb_odBoxOk 2
      ⟨1285, 1301, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_150 :
    m7bblo_07abb_odBoxOk 2
      ⟨1301, 1333, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_151 :
    m7bblo_07abb_odBoxOk 2
      ⟨1333, 1365, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_152 :
    m7bblo_07abb_odBoxOk 2
      ⟨1365, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_153 :
    m7bblo_07abb_odBoxOk 2
      ⟨1397, 1429, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_154 :
    m7bblo_07abb_odBoxOk 2
      ⟨1429, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_155 :
    m7bblo_07abb_odBoxOk 2
      ⟨1461, 1493, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_156 :
    m7bblo_07abb_odBoxOk 2
      ⟨1493, 1525, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_157 :
    m7bblo_07abb_odBoxOk 2
      ⟨1525, 1557, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_158 :
    m7bblo_07abb_odBoxOk 2
      ⟨1557, 1589, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_159 :
    m7bblo_07abb_odBoxOk 2
      ⟨1589, 1621, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_160 :
    m7bblo_07abb_odBoxOk 2
      ⟨1621, 1653, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_161 :
    m7bblo_07abb_odBoxOk 2
      ⟨1653, 1685, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_162 :
    m7bblo_07abb_odBoxOk 2
      ⟨1685, 1717, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_163 :
    m7bblo_07abb_odBoxOk 2
      ⟨1717, 1749, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_164 :
    m7bblo_07abb_odBoxOk 2
      ⟨1749, 1813, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_165 :
    m7bblo_07abb_odBoxOk 2
      ⟨1813, 1877, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_166 :
    m7bblo_07abb_odBoxOk 2
      ⟨1877, 1941, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_167 :
    m7bblo_07abb_odBoxOk 2
      ⟨1941, 2005, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_168 :
    m7bblo_07abb_odBoxOk 2
      ⟨2005, 2069, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_169 :
    m7bblo_07abb_odBoxOk 2
      ⟨2069, 2133, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_170 :
    m7bblo_07abb_odBoxOk 2
      ⟨2133, 2197, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_171 :
    m7bblo_07abb_odBoxOk 2
      ⟨2197, 2261, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_172 :
    m7bblo_07abb_odBoxOk 2
      ⟨2261, 2325, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_173 :
    m7bblo_07abb_odBoxOk 2
      ⟨2325, 2389, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_174 :
    m7bblo_07abb_odBoxOk 2
      ⟨2389, 2453, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_175 :
    m7bblo_07abb_odBoxOk 2
      ⟨2453, 2517, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_176 :
    m7bblo_07abb_odBoxOk 2
      ⟨2517, 2645, 128, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_177 :
    m7bblo_07abb_odBoxOk 2
      ⟨2645, 2773, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_178 :
    m7bblo_07abb_odBoxOk 2
      ⟨2773, 2901, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_179 :
    m7bblo_07abb_odBoxOk 2
      ⟨2901, 3029, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_180 :
    m7bblo_07abb_odBoxOk 2
      ⟨3029, 3157, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_181 :
    m7bblo_07abb_odBoxOk 2
      ⟨3157, 3285, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_182 :
    m7bblo_07abb_odBoxOk 2
      ⟨3285, 3413, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_183 :
    m7bblo_07abb_odBoxOk 2
      ⟨3413, 3541, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_184 :
    m7bblo_07abb_odBoxOk 2
      ⟨3541, 3669, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_185 :
    m7bblo_07abb_odBoxOk 2
      ⟨3669, 3797, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_186 :
    m7bblo_07abb_odBoxOk 2
      ⟨3797, 3925, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_187 :
    m7bblo_07abb_odBoxOk 2
      ⟨3925, 4053, 128, 18, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_188 :
    m7bblo_07abb_odBoxOk 2
      ⟨4053, 4309, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_189 :
    m7bblo_07abb_odBoxOk 2
      ⟨4309, 4565, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_190 :
    m7bblo_07abb_odBoxOk 2
      ⟨4565, 4821, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_191 :
    m7bblo_07abb_odBoxOk 2
      ⟨4821, 5077, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_192 :
    m7bblo_07abb_odBoxOk 2
      ⟨5077, 5333, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_193 :
    m7bblo_07abb_odBoxOk 2
      ⟨5333, 5589, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_194 :
    m7bblo_07abb_odBoxOk 2
      ⟨5589, 5845, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_195 :
    m7bblo_07abb_odBoxOk 2
      ⟨5845, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07abb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 2
      48 1
      279 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 2
      48 1
      3 1 (m7bblo_07abb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_59 <|
  hr
private theorem m7bblo_07abb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 2
      48 1
      845 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 2
      48 1
      279 64 (m7bblo_07abb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_119 <|
  hr
private theorem m7bblo_07abb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 2
      48 1
      3029 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 2
      48 1
      845 128 (m7bblo_07abb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_179 <|
  hr
private theorem m7bblo_07abb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 2
      48 1
      3029 128 m7bblo_07abb_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07abb_od2_195 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_07abb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_07abb_pPos m7bblo_07abb_pNeg m7bblo_07abb_pPosCol m7bblo_07abb_pNegCol
      8228 8240 21435 21450 16000 2
      48 1
      3 1 m7bblo_07abb_od2_boxes = true :=
  m7bblo_07abb_od2_ok_s0 <|
  m7bblo_07abb_od2_ok_s1 <|
  m7bblo_07abb_od2_ok_s2 <|
  m7bblo_07abb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
