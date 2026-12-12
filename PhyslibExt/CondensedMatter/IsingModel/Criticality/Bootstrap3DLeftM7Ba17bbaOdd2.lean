/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17bbaCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.515]x[1.3325,1.33375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7ba_17bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_17bba_od2_0 :
    m7ba_17bba_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_1 :
    m7ba_17bba_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_2 :
    m7ba_17bba_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_3 :
    m7ba_17bba_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_4 :
    m7ba_17bba_odBoxOk 2
      ⟨106, 107, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_5 :
    m7ba_17bba_odBoxOk 2
      ⟨107, 108, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_6 :
    m7ba_17bba_odBoxOk 2
      ⟨108, 109, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_7 :
    m7ba_17bba_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_8 :
    m7ba_17bba_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_9 :
    m7ba_17bba_odBoxOk 2
      ⟨111, 112, 32, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_10 :
    m7ba_17bba_odBoxOk 2
      ⟨224, 225, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_11 :
    m7ba_17bba_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_12 :
    m7ba_17bba_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_13 :
    m7ba_17bba_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_14 :
    m7ba_17bba_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_15 :
    m7ba_17bba_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_16 :
    m7ba_17bba_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_17 :
    m7ba_17bba_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_18 :
    m7ba_17bba_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_19 :
    m7ba_17bba_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_20 :
    m7ba_17bba_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_21 :
    m7ba_17bba_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_22 :
    m7ba_17bba_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_23 :
    m7ba_17bba_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_24 :
    m7ba_17bba_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_25 :
    m7ba_17bba_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_26 :
    m7ba_17bba_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_27 :
    m7ba_17bba_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_28 :
    m7ba_17bba_odBoxOk 2
      ⟨242, 243, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_29 :
    m7ba_17bba_odBoxOk 2
      ⟨243, 244, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_30 :
    m7ba_17bba_odBoxOk 2
      ⟨122, 123, 32, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_31 :
    m7ba_17bba_odBoxOk 2
      ⟨123, 124, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_32 :
    m7ba_17bba_odBoxOk 2
      ⟨124, 125, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_33 :
    m7ba_17bba_odBoxOk 2
      ⟨125, 126, 32, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_34 :
    m7ba_17bba_odBoxOk 2
      ⟨252, 253, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_35 :
    m7ba_17bba_odBoxOk 2
      ⟨253, 254, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_36 :
    m7ba_17bba_odBoxOk 2
      ⟨254, 255, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_37 :
    m7ba_17bba_odBoxOk 2
      ⟨255, 256, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_38 :
    m7ba_17bba_odBoxOk 2
      ⟨256, 257, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_39 :
    m7ba_17bba_odBoxOk 2
      ⟨257, 258, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_40 :
    m7ba_17bba_odBoxOk 2
      ⟨258, 259, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_41 :
    m7ba_17bba_odBoxOk 2
      ⟨259, 260, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_42 :
    m7ba_17bba_odBoxOk 2
      ⟨260, 261, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_43 :
    m7ba_17bba_odBoxOk 2
      ⟨261, 262, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_44 :
    m7ba_17bba_odBoxOk 2
      ⟨262, 263, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_45 :
    m7ba_17bba_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_46 :
    m7ba_17bba_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_47 :
    m7ba_17bba_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_48 :
    m7ba_17bba_odBoxOk 2
      ⟨266, 267, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_49 :
    m7ba_17bba_odBoxOk 2
      ⟨267, 268, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_50 :
    m7ba_17bba_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_51 :
    m7ba_17bba_odBoxOk 2
      ⟨269, 270, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_52 :
    m7ba_17bba_odBoxOk 2
      ⟨270, 271, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_53 :
    m7ba_17bba_odBoxOk 2
      ⟨271, 272, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_54 :
    m7ba_17bba_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_55 :
    m7ba_17bba_odBoxOk 2
      ⟨545, 546, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_56 :
    m7ba_17bba_odBoxOk 2
      ⟨546, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_57 :
    m7ba_17bba_odBoxOk 2
      ⟨547, 548, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_58 :
    m7ba_17bba_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_59 :
    m7ba_17bba_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_60 :
    m7ba_17bba_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_61 :
    m7ba_17bba_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_62 :
    m7ba_17bba_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_63 :
    m7ba_17bba_odBoxOk 2
      ⟨553, 555, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_64 :
    m7ba_17bba_odBoxOk 2
      ⟨555, 557, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_65 :
    m7ba_17bba_odBoxOk 2
      ⟨557, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_66 :
    m7ba_17bba_odBoxOk 2
      ⟨559, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_67 :
    m7ba_17bba_odBoxOk 2
      ⟨561, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_68 :
    m7ba_17bba_odBoxOk 2
      ⟨563, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_69 :
    m7ba_17bba_odBoxOk 2
      ⟨565, 567, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_70 :
    m7ba_17bba_odBoxOk 2
      ⟨567, 569, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_71 :
    m7ba_17bba_odBoxOk 2
      ⟨569, 571, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_72 :
    m7ba_17bba_odBoxOk 2
      ⟨571, 573, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_73 :
    m7ba_17bba_odBoxOk 2
      ⟨573, 575, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_74 :
    m7ba_17bba_odBoxOk 2
      ⟨575, 577, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_75 :
    m7ba_17bba_odBoxOk 2
      ⟨577, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_76 :
    m7ba_17bba_odBoxOk 2
      ⟨581, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_77 :
    m7ba_17bba_odBoxOk 2
      ⟨585, 589, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_78 :
    m7ba_17bba_odBoxOk 2
      ⟨589, 593, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_79 :
    m7ba_17bba_odBoxOk 2
      ⟨593, 597, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_80 :
    m7ba_17bba_odBoxOk 2
      ⟨597, 601, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_81 :
    m7ba_17bba_odBoxOk 2
      ⟨601, 605, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_82 :
    m7ba_17bba_odBoxOk 2
      ⟨605, 609, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_83 :
    m7ba_17bba_odBoxOk 2
      ⟨609, 613, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_84 :
    m7ba_17bba_odBoxOk 2
      ⟨613, 617, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_85 :
    m7ba_17bba_odBoxOk 2
      ⟨617, 621, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_86 :
    m7ba_17bba_odBoxOk 2
      ⟨621, 625, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_87 :
    m7ba_17bba_odBoxOk 2
      ⟨625, 629, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_88 :
    m7ba_17bba_odBoxOk 2
      ⟨629, 633, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_89 :
    m7ba_17bba_odBoxOk 2
      ⟨633, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_90 :
    m7ba_17bba_odBoxOk 2
      ⟨641, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_91 :
    m7ba_17bba_odBoxOk 2
      ⟨649, 657, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_92 :
    m7ba_17bba_odBoxOk 2
      ⟨657, 665, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_93 :
    m7ba_17bba_odBoxOk 2
      ⟨665, 673, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_94 :
    m7ba_17bba_odBoxOk 2
      ⟨673, 681, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_95 :
    m7ba_17bba_odBoxOk 2
      ⟨681, 689, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_96 :
    m7ba_17bba_odBoxOk 2
      ⟨689, 697, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_97 :
    m7ba_17bba_odBoxOk 2
      ⟨697, 705, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_98 :
    m7ba_17bba_odBoxOk 2
      ⟨705, 713, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_99 :
    m7ba_17bba_odBoxOk 2
      ⟨713, 721, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_100 :
    m7ba_17bba_odBoxOk 2
      ⟨721, 729, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_101 :
    m7ba_17bba_odBoxOk 2
      ⟨729, 737, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_102 :
    m7ba_17bba_odBoxOk 2
      ⟨737, 745, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_103 :
    m7ba_17bba_odBoxOk 2
      ⟨745, 753, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_104 :
    m7ba_17bba_odBoxOk 2
      ⟨753, 761, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_105 :
    m7ba_17bba_odBoxOk 2
      ⟨761, 769, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_106 :
    m7ba_17bba_odBoxOk 2
      ⟨769, 777, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_107 :
    m7ba_17bba_odBoxOk 2
      ⟨777, 785, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_108 :
    m7ba_17bba_odBoxOk 2
      ⟨785, 793, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_109 :
    m7ba_17bba_odBoxOk 2
      ⟨793, 801, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_110 :
    m7ba_17bba_odBoxOk 2
      ⟨801, 809, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_111 :
    m7ba_17bba_odBoxOk 2
      ⟨809, 817, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_112 :
    m7ba_17bba_odBoxOk 2
      ⟨817, 825, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_113 :
    m7ba_17bba_odBoxOk 2
      ⟨825, 833, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_114 :
    m7ba_17bba_odBoxOk 2
      ⟨833, 841, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_115 :
    m7ba_17bba_odBoxOk 2
      ⟨841, 849, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_116 :
    m7ba_17bba_odBoxOk 2
      ⟨849, 857, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_117 :
    m7ba_17bba_odBoxOk 2
      ⟨857, 865, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_118 :
    m7ba_17bba_odBoxOk 2
      ⟨865, 873, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_119 :
    m7ba_17bba_odBoxOk 2
      ⟨873, 881, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_120 :
    m7ba_17bba_odBoxOk 2
      ⟨881, 889, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_121 :
    m7ba_17bba_odBoxOk 2
      ⟨889, 897, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_122 :
    m7ba_17bba_odBoxOk 2
      ⟨897, 905, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_123 :
    m7ba_17bba_odBoxOk 2
      ⟨905, 913, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_124 :
    m7ba_17bba_odBoxOk 2
      ⟨913, 921, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_125 :
    m7ba_17bba_odBoxOk 2
      ⟨921, 929, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_126 :
    m7ba_17bba_odBoxOk 2
      ⟨929, 937, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_127 :
    m7ba_17bba_odBoxOk 2
      ⟨937, 945, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_128 :
    m7ba_17bba_odBoxOk 2
      ⟨945, 953, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_129 :
    m7ba_17bba_odBoxOk 2
      ⟨953, 969, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_130 :
    m7ba_17bba_odBoxOk 2
      ⟨969, 985, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_131 :
    m7ba_17bba_odBoxOk 2
      ⟨985, 1001, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_132 :
    m7ba_17bba_odBoxOk 2
      ⟨1001, 1017, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_133 :
    m7ba_17bba_odBoxOk 2
      ⟨1017, 1033, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_134 :
    m7ba_17bba_odBoxOk 2
      ⟨1033, 1049, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_135 :
    m7ba_17bba_odBoxOk 2
      ⟨1049, 1065, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_136 :
    m7ba_17bba_odBoxOk 2
      ⟨1065, 1081, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_137 :
    m7ba_17bba_odBoxOk 2
      ⟨1081, 1097, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_138 :
    m7ba_17bba_odBoxOk 2
      ⟨1097, 1113, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_139 :
    m7ba_17bba_odBoxOk 2
      ⟨1113, 1129, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_140 :
    m7ba_17bba_odBoxOk 2
      ⟨1129, 1145, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_141 :
    m7ba_17bba_odBoxOk 2
      ⟨1145, 1161, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_142 :
    m7ba_17bba_odBoxOk 2
      ⟨1161, 1177, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_143 :
    m7ba_17bba_odBoxOk 2
      ⟨1177, 1193, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_144 :
    m7ba_17bba_odBoxOk 2
      ⟨1193, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_145 :
    m7ba_17bba_odBoxOk 2
      ⟨1209, 1225, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_146 :
    m7ba_17bba_odBoxOk 2
      ⟨1225, 1241, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_147 :
    m7ba_17bba_odBoxOk 2
      ⟨1241, 1257, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_148 :
    m7ba_17bba_odBoxOk 2
      ⟨1257, 1273, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_149 :
    m7ba_17bba_odBoxOk 2
      ⟨1273, 1289, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_150 :
    m7ba_17bba_odBoxOk 2
      ⟨1289, 1305, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_151 :
    m7ba_17bba_odBoxOk 2
      ⟨1305, 1337, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_152 :
    m7ba_17bba_odBoxOk 2
      ⟨1337, 1369, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_153 :
    m7ba_17bba_odBoxOk 2
      ⟨1369, 1401, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_154 :
    m7ba_17bba_odBoxOk 2
      ⟨1401, 1433, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_155 :
    m7ba_17bba_odBoxOk 2
      ⟨1433, 1465, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_156 :
    m7ba_17bba_odBoxOk 2
      ⟨1465, 1497, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_157 :
    m7ba_17bba_odBoxOk 2
      ⟨1497, 1529, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_158 :
    m7ba_17bba_odBoxOk 2
      ⟨1529, 1561, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_159 :
    m7ba_17bba_odBoxOk 2
      ⟨1561, 1593, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_160 :
    m7ba_17bba_odBoxOk 2
      ⟨1593, 1625, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_161 :
    m7ba_17bba_odBoxOk 2
      ⟨1625, 1657, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_162 :
    m7ba_17bba_odBoxOk 2
      ⟨1657, 1689, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_163 :
    m7ba_17bba_odBoxOk 2
      ⟨1689, 1721, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_164 :
    m7ba_17bba_odBoxOk 2
      ⟨1721, 1753, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_165 :
    m7ba_17bba_odBoxOk 2
      ⟨1753, 1785, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_166 :
    m7ba_17bba_odBoxOk 2
      ⟨1785, 1849, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_167 :
    m7ba_17bba_odBoxOk 2
      ⟨1849, 1913, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_168 :
    m7ba_17bba_odBoxOk 2
      ⟨1913, 1977, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_169 :
    m7ba_17bba_odBoxOk 2
      ⟨1977, 2041, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_170 :
    m7ba_17bba_odBoxOk 2
      ⟨2041, 2105, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_171 :
    m7ba_17bba_odBoxOk 2
      ⟨2105, 2169, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_172 :
    m7ba_17bba_odBoxOk 2
      ⟨2169, 2233, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_173 :
    m7ba_17bba_odBoxOk 2
      ⟨2233, 2297, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_174 :
    m7ba_17bba_odBoxOk 2
      ⟨2297, 2361, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_175 :
    m7ba_17bba_odBoxOk 2
      ⟨2361, 2425, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_176 :
    m7ba_17bba_odBoxOk 2
      ⟨2425, 2489, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_177 :
    m7ba_17bba_odBoxOk 2
      ⟨2489, 2553, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_178 :
    m7ba_17bba_odBoxOk 2
      ⟨2553, 2617, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_179 :
    m7ba_17bba_odBoxOk 2
      ⟨2617, 2745, 128, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_180 :
    m7ba_17bba_odBoxOk 2
      ⟨2745, 2873, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_181 :
    m7ba_17bba_odBoxOk 2
      ⟨2873, 3001, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_182 :
    m7ba_17bba_odBoxOk 2
      ⟨3001, 3129, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_183 :
    m7ba_17bba_odBoxOk 2
      ⟨3129, 3257, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_184 :
    m7ba_17bba_odBoxOk 2
      ⟨3257, 3385, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_185 :
    m7ba_17bba_odBoxOk 2
      ⟨3385, 3513, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_186 :
    m7ba_17bba_odBoxOk 2
      ⟨3513, 3641, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_187 :
    m7ba_17bba_odBoxOk 2
      ⟨3641, 3769, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_188 :
    m7ba_17bba_odBoxOk 2
      ⟨3769, 3897, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_189 :
    m7ba_17bba_odBoxOk 2
      ⟨3897, 4025, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_190 :
    m7ba_17bba_odBoxOk 2
      ⟨4025, 4153, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_191 :
    m7ba_17bba_odBoxOk 2
      ⟨4153, 4281, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_192 :
    m7ba_17bba_odBoxOk 2
      ⟨4281, 4537, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_193 :
    m7ba_17bba_odBoxOk 2
      ⟨4537, 4793, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_194 :
    m7ba_17bba_odBoxOk 2
      ⟨4793, 5049, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_195 :
    m7ba_17bba_odBoxOk 2
      ⟨5049, 5305, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_196 :
    m7ba_17bba_odBoxOk 2
      ⟨5305, 5561, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_197 :
    m7ba_17bba_odBoxOk 2
      ⟨5561, 5817, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_198 :
    m7ba_17bba_odBoxOk 2
      ⟨5817, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bba_pPos m7ba_17bba_pNeg m7ba_17bba_pPosCol m7ba_17bba_pNegCol
      2057 2060 5330 5335 4000 2
      48 1
      550 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bba_pPos m7ba_17bba_pNeg m7ba_17bba_pPosCol m7ba_17bba_pNegCol
      2057 2060 5330 5335 4000 2
      48 1
      3 1 (m7ba_17bba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_59 <|
  hr
private theorem m7ba_17bba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bba_pPos m7ba_17bba_pNeg m7ba_17bba_pPosCol m7ba_17bba_pNegCol
      2057 2060 5330 5335 4000 2
      48 1
      881 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bba_pPos m7ba_17bba_pNeg m7ba_17bba_pPosCol m7ba_17bba_pNegCol
      2057 2060 5330 5335 4000 2
      48 1
      550 128 (m7ba_17bba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_119 <|
  hr
private theorem m7ba_17bba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bba_pPos m7ba_17bba_pNeg m7ba_17bba_pPosCol m7ba_17bba_pNegCol
      2057 2060 5330 5335 4000 2
      48 1
      2745 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bba_pPos m7ba_17bba_pNeg m7ba_17bba_pPosCol m7ba_17bba_pNegCol
      2057 2060 5330 5335 4000 2
      48 1
      881 128 (m7ba_17bba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_179 <|
  hr
private theorem m7ba_17bba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bba_pPos m7ba_17bba_pNeg m7ba_17bba_pPosCol m7ba_17bba_pNegCol
      2057 2060 5330 5335 4000 2
      48 1
      2745 128 m7ba_17bba_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bba_od2_198 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_17bba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bba_pPos m7ba_17bba_pNeg m7ba_17bba_pPosCol m7ba_17bba_pNegCol
      2057 2060 5330 5335 4000 2
      48 1
      3 1 m7ba_17bba_od2_boxes = true :=
  m7ba_17bba_od2_ok_s0 <|
  m7ba_17bba_od2_ok_s1 <|
  m7ba_17bba_od2_ok_s2 <|
  m7ba_17bba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
