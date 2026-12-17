/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A05bCore

/-!
# Mixed Odd Chunk 2 for `[0.517525,0.5177]x[1.39825,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r3a_05b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_05b_od2_0 :
    b6r3a_05b_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_1 :
    b6r3a_05b_odBoxOk 2
      ⟨49, 50, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_2 :
    b6r3a_05b_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_3 :
    b6r3a_05b_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_4 :
    b6r3a_05b_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_5 :
    b6r3a_05b_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_6 :
    b6r3a_05b_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_7 :
    b6r3a_05b_odBoxOk 2
      ⟨55, 56, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_8 :
    b6r3a_05b_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_9 :
    b6r3a_05b_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_10 :
    b6r3a_05b_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_11 :
    b6r3a_05b_odBoxOk 2
      ⟨115, 116, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_12 :
    b6r3a_05b_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_13 :
    b6r3a_05b_odBoxOk 2
      ⟨117, 118, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_14 :
    b6r3a_05b_odBoxOk 2
      ⟨236, 237, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_15 :
    b6r3a_05b_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_16 :
    b6r3a_05b_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_17 :
    b6r3a_05b_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_18 :
    b6r3a_05b_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_19 :
    b6r3a_05b_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_20 :
    b6r3a_05b_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_21 :
    b6r3a_05b_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_22 :
    b6r3a_05b_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_23 :
    b6r3a_05b_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_24 :
    b6r3a_05b_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_25 :
    b6r3a_05b_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_26 :
    b6r3a_05b_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_27 :
    b6r3a_05b_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_28 :
    b6r3a_05b_odBoxOk 2
      ⟨250, 251, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_29 :
    b6r3a_05b_odBoxOk 2
      ⟨251, 252, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_30 :
    b6r3a_05b_odBoxOk 2
      ⟨252, 253, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_31 :
    b6r3a_05b_odBoxOk 2
      ⟨253, 254, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_32 :
    b6r3a_05b_odBoxOk 2
      ⟨508, 509, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_33 :
    b6r3a_05b_odBoxOk 2
      ⟨509, 510, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_34 :
    b6r3a_05b_odBoxOk 2
      ⟨510, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_35 :
    b6r3a_05b_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_36 :
    b6r3a_05b_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_37 :
    b6r3a_05b_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_38 :
    b6r3a_05b_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_39 :
    b6r3a_05b_odBoxOk 2
      ⟨515, 516, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_40 :
    b6r3a_05b_odBoxOk 2
      ⟨516, 517, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_41 :
    b6r3a_05b_odBoxOk 2
      ⟨517, 518, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_42 :
    b6r3a_05b_odBoxOk 2
      ⟨518, 519, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_43 :
    b6r3a_05b_odBoxOk 2
      ⟨519, 520, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_44 :
    b6r3a_05b_odBoxOk 2
      ⟨520, 521, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_45 :
    b6r3a_05b_odBoxOk 2
      ⟨521, 522, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_46 :
    b6r3a_05b_odBoxOk 2
      ⟨522, 523, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_47 :
    b6r3a_05b_odBoxOk 2
      ⟨523, 524, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_48 :
    b6r3a_05b_odBoxOk 2
      ⟨524, 525, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_49 :
    b6r3a_05b_odBoxOk 2
      ⟨1050, 1051, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_50 :
    b6r3a_05b_odBoxOk 2
      ⟨1051, 1052, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_51 :
    b6r3a_05b_odBoxOk 2
      ⟨1052, 1053, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_52 :
    b6r3a_05b_odBoxOk 2
      ⟨1053, 1054, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_53 :
    b6r3a_05b_odBoxOk 2
      ⟨1054, 1055, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_54 :
    b6r3a_05b_odBoxOk 2
      ⟨1055, 1056, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_55 :
    b6r3a_05b_odBoxOk 2
      ⟨1056, 1057, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_56 :
    b6r3a_05b_odBoxOk 2
      ⟨1057, 1058, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_57 :
    b6r3a_05b_odBoxOk 2
      ⟨1058, 1059, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_58 :
    b6r3a_05b_odBoxOk 2
      ⟨1059, 1060, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_59 :
    b6r3a_05b_odBoxOk 2
      ⟨530, 531, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_60 :
    b6r3a_05b_odBoxOk 2
      ⟨531, 532, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_61 :
    b6r3a_05b_odBoxOk 2
      ⟨532, 533, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_62 :
    b6r3a_05b_odBoxOk 2
      ⟨533, 534, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_63 :
    b6r3a_05b_odBoxOk 2
      ⟨534, 535, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_64 :
    b6r3a_05b_odBoxOk 2
      ⟨535, 536, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_65 :
    b6r3a_05b_odBoxOk 2
      ⟨536, 537, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_66 :
    b6r3a_05b_odBoxOk 2
      ⟨537, 538, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_67 :
    b6r3a_05b_odBoxOk 2
      ⟨538, 539, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_68 :
    b6r3a_05b_odBoxOk 2
      ⟨539, 540, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_69 :
    b6r3a_05b_odBoxOk 2
      ⟨540, 541, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_70 :
    b6r3a_05b_odBoxOk 2
      ⟨541, 542, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_71 :
    b6r3a_05b_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_72 :
    b6r3a_05b_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_73 :
    b6r3a_05b_odBoxOk 2
      ⟨544, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_74 :
    b6r3a_05b_odBoxOk 2
      ⟨545, 546, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_75 :
    b6r3a_05b_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_76 :
    b6r3a_05b_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_77 :
    b6r3a_05b_odBoxOk 2
      ⟨548, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_78 :
    b6r3a_05b_odBoxOk 2
      ⟨549, 550, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_79 :
    b6r3a_05b_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_80 :
    b6r3a_05b_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_81 :
    b6r3a_05b_odBoxOk 2
      ⟨276, 277, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_82 :
    b6r3a_05b_odBoxOk 2
      ⟨277, 278, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_83 :
    b6r3a_05b_odBoxOk 2
      ⟨278, 279, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_84 :
    b6r3a_05b_odBoxOk 2
      ⟨279, 280, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_85 :
    b6r3a_05b_odBoxOk 2
      ⟨280, 281, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_86 :
    b6r3a_05b_odBoxOk 2
      ⟨281, 282, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_87 :
    b6r3a_05b_odBoxOk 2
      ⟨282, 283, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_88 :
    b6r3a_05b_odBoxOk 2
      ⟨283, 284, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_89 :
    b6r3a_05b_odBoxOk 2
      ⟨284, 285, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_90 :
    b6r3a_05b_odBoxOk 2
      ⟨285, 286, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_91 :
    b6r3a_05b_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_92 :
    b6r3a_05b_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_93 :
    b6r3a_05b_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_94 :
    b6r3a_05b_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_95 :
    b6r3a_05b_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_96 :
    b6r3a_05b_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_97 :
    b6r3a_05b_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_98 :
    b6r3a_05b_odBoxOk 2
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_99 :
    b6r3a_05b_odBoxOk 2
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_100 :
    b6r3a_05b_odBoxOk 2
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_101 :
    b6r3a_05b_odBoxOk 2
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_102 :
    b6r3a_05b_odBoxOk 2
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_103 :
    b6r3a_05b_odBoxOk 2
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_104 :
    b6r3a_05b_odBoxOk 2
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_105 :
    b6r3a_05b_odBoxOk 2
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_106 :
    b6r3a_05b_odBoxOk 2
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_107 :
    b6r3a_05b_odBoxOk 2
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_108 :
    b6r3a_05b_odBoxOk 2
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_109 :
    b6r3a_05b_odBoxOk 2
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_110 :
    b6r3a_05b_odBoxOk 2
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_111 :
    b6r3a_05b_odBoxOk 2
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_112 :
    b6r3a_05b_odBoxOk 2
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_113 :
    b6r3a_05b_odBoxOk 2
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_114 :
    b6r3a_05b_odBoxOk 2
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_115 :
    b6r3a_05b_odBoxOk 2
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_116 :
    b6r3a_05b_odBoxOk 2
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_117 :
    b6r3a_05b_odBoxOk 2
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_118 :
    b6r3a_05b_odBoxOk 2
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_119 :
    b6r3a_05b_odBoxOk 2
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_120 :
    b6r3a_05b_odBoxOk 2
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_121 :
    b6r3a_05b_odBoxOk 2
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_122 :
    b6r3a_05b_odBoxOk 2
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_123 :
    b6r3a_05b_odBoxOk 2
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_124 :
    b6r3a_05b_odBoxOk 2
      ⟨319, 320, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_125 :
    b6r3a_05b_odBoxOk 2
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_126 :
    b6r3a_05b_odBoxOk 2
      ⟨321, 322, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_127 :
    b6r3a_05b_odBoxOk 2
      ⟨322, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_128 :
    b6r3a_05b_odBoxOk 2
      ⟨323, 324, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_129 :
    b6r3a_05b_odBoxOk 2
      ⟨324, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_130 :
    b6r3a_05b_odBoxOk 2
      ⟨325, 326, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_131 :
    b6r3a_05b_odBoxOk 2
      ⟨326, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_132 :
    b6r3a_05b_odBoxOk 2
      ⟨327, 328, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_133 :
    b6r3a_05b_odBoxOk 2
      ⟨328, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_134 :
    b6r3a_05b_odBoxOk 2
      ⟨329, 330, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_135 :
    b6r3a_05b_odBoxOk 2
      ⟨330, 331, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_136 :
    b6r3a_05b_odBoxOk 2
      ⟨331, 332, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_137 :
    b6r3a_05b_odBoxOk 2
      ⟨332, 333, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_138 :
    b6r3a_05b_odBoxOk 2
      ⟨333, 334, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_139 :
    b6r3a_05b_odBoxOk 2
      ⟨334, 335, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_140 :
    b6r3a_05b_odBoxOk 2
      ⟨335, 336, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_141 :
    b6r3a_05b_odBoxOk 2
      ⟨336, 337, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_142 :
    b6r3a_05b_odBoxOk 2
      ⟨337, 338, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_143 :
    b6r3a_05b_odBoxOk 2
      ⟨338, 339, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_144 :
    b6r3a_05b_odBoxOk 2
      ⟨339, 340, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_145 :
    b6r3a_05b_odBoxOk 2
      ⟨340, 341, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_146 :
    b6r3a_05b_odBoxOk 2
      ⟨341, 342, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_147 :
    b6r3a_05b_odBoxOk 2
      ⟨342, 343, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_148 :
    b6r3a_05b_odBoxOk 2
      ⟨343, 344, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_149 :
    b6r3a_05b_odBoxOk 2
      ⟨344, 345, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_150 :
    b6r3a_05b_odBoxOk 2
      ⟨345, 346, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_151 :
    b6r3a_05b_odBoxOk 2
      ⟨346, 347, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_152 :
    b6r3a_05b_odBoxOk 2
      ⟨694, 695, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_153 :
    b6r3a_05b_odBoxOk 2
      ⟨695, 696, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_154 :
    b6r3a_05b_odBoxOk 2
      ⟨696, 697, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_155 :
    b6r3a_05b_odBoxOk 2
      ⟨697, 698, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_156 :
    b6r3a_05b_odBoxOk 2
      ⟨698, 699, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_157 :
    b6r3a_05b_odBoxOk 2
      ⟨699, 700, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_158 :
    b6r3a_05b_odBoxOk 2
      ⟨700, 701, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_159 :
    b6r3a_05b_odBoxOk 2
      ⟨701, 702, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_160 :
    b6r3a_05b_odBoxOk 2
      ⟨702, 703, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_161 :
    b6r3a_05b_odBoxOk 2
      ⟨703, 704, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_162 :
    b6r3a_05b_odBoxOk 2
      ⟨704, 705, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_163 :
    b6r3a_05b_odBoxOk 2
      ⟨705, 706, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_164 :
    b6r3a_05b_odBoxOk 2
      ⟨706, 707, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_165 :
    b6r3a_05b_odBoxOk 2
      ⟨707, 708, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_166 :
    b6r3a_05b_odBoxOk 2
      ⟨708, 709, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_167 :
    b6r3a_05b_odBoxOk 2
      ⟨709, 710, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_168 :
    b6r3a_05b_odBoxOk 2
      ⟨710, 711, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_169 :
    b6r3a_05b_odBoxOk 2
      ⟨711, 712, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_170 :
    b6r3a_05b_odBoxOk 2
      ⟨712, 713, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_171 :
    b6r3a_05b_odBoxOk 2
      ⟨713, 714, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_172 :
    b6r3a_05b_odBoxOk 2
      ⟨714, 715, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_173 :
    b6r3a_05b_odBoxOk 2
      ⟨715, 716, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_174 :
    b6r3a_05b_odBoxOk 2
      ⟨716, 717, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_175 :
    b6r3a_05b_odBoxOk 2
      ⟨717, 718, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_176 :
    b6r3a_05b_odBoxOk 2
      ⟨718, 719, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_177 :
    b6r3a_05b_odBoxOk 2
      ⟨719, 720, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_178 :
    b6r3a_05b_odBoxOk 2
      ⟨720, 721, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_179 :
    b6r3a_05b_odBoxOk 2
      ⟨721, 722, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_180 :
    b6r3a_05b_odBoxOk 2
      ⟨722, 723, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_181 :
    b6r3a_05b_odBoxOk 2
      ⟨723, 724, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_182 :
    b6r3a_05b_odBoxOk 2
      ⟨724, 725, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_183 :
    b6r3a_05b_odBoxOk 2
      ⟨725, 726, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_184 :
    b6r3a_05b_odBoxOk 2
      ⟨726, 727, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_185 :
    b6r3a_05b_odBoxOk 2
      ⟨727, 728, 128, 43, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_186 :
    b6r3a_05b_odBoxOk 2
      ⟨728, 729, 128, 43, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_187 :
    b6r3a_05b_odBoxOk 2
      ⟨1458, 1459, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_188 :
    b6r3a_05b_odBoxOk 2
      ⟨1459, 1460, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_189 :
    b6r3a_05b_odBoxOk 2
      ⟨1460, 1461, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_190 :
    b6r3a_05b_odBoxOk 2
      ⟨1461, 1462, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_191 :
    b6r3a_05b_odBoxOk 2
      ⟨1462, 1463, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_192 :
    b6r3a_05b_odBoxOk 2
      ⟨1463, 1464, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_193 :
    b6r3a_05b_odBoxOk 2
      ⟨1464, 1465, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_194 :
    b6r3a_05b_odBoxOk 2
      ⟨1465, 1466, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_195 :
    b6r3a_05b_odBoxOk 2
      ⟨1466, 1467, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_196 :
    b6r3a_05b_odBoxOk 2
      ⟨1467, 1468, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_197 :
    b6r3a_05b_odBoxOk 2
      ⟨1468, 1469, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_198 :
    b6r3a_05b_odBoxOk 2
      ⟨1469, 1470, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_199 :
    b6r3a_05b_odBoxOk 2
      ⟨1470, 1471, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_200 :
    b6r3a_05b_odBoxOk 2
      ⟨1471, 1472, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_201 :
    b6r3a_05b_odBoxOk 2
      ⟨1472, 1473, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_202 :
    b6r3a_05b_odBoxOk 2
      ⟨1473, 1474, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_203 :
    b6r3a_05b_odBoxOk 2
      ⟨1474, 1475, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_204 :
    b6r3a_05b_odBoxOk 2
      ⟨1475, 1476, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_205 :
    b6r3a_05b_odBoxOk 2
      ⟨1476, 1477, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_206 :
    b6r3a_05b_odBoxOk 2
      ⟨1477, 1478, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_207 :
    b6r3a_05b_odBoxOk 2
      ⟨1478, 1479, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_208 :
    b6r3a_05b_odBoxOk 2
      ⟨1479, 1480, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_209 :
    b6r3a_05b_odBoxOk 2
      ⟨1480, 1481, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_210 :
    b6r3a_05b_odBoxOk 2
      ⟨1481, 1482, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_211 :
    b6r3a_05b_odBoxOk 2
      ⟨1482, 1483, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_212 :
    b6r3a_05b_odBoxOk 2
      ⟨1483, 1484, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_213 :
    b6r3a_05b_odBoxOk 2
      ⟨1484, 1485, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_214 :
    b6r3a_05b_odBoxOk 2
      ⟨1485, 1486, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_215 :
    b6r3a_05b_odBoxOk 2
      ⟨1486, 1487, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_216 :
    b6r3a_05b_odBoxOk 2
      ⟨1487, 1488, 256, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_217 :
    b6r3a_05b_odBoxOk 2
      ⟨1488, 1489, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_218 :
    b6r3a_05b_odBoxOk 2
      ⟨1489, 1490, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_219 :
    b6r3a_05b_odBoxOk 2
      ⟨1490, 1491, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_220 :
    b6r3a_05b_odBoxOk 2
      ⟨1491, 1492, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_221 :
    b6r3a_05b_odBoxOk 2
      ⟨1492, 1493, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_222 :
    b6r3a_05b_odBoxOk 2
      ⟨1493, 1494, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_223 :
    b6r3a_05b_odBoxOk 2
      ⟨1494, 1495, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_224 :
    b6r3a_05b_odBoxOk 2
      ⟨1495, 1496, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_225 :
    b6r3a_05b_odBoxOk 2
      ⟨1496, 1497, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_226 :
    b6r3a_05b_odBoxOk 2
      ⟨1497, 1498, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_227 :
    b6r3a_05b_odBoxOk 2
      ⟨1498, 1499, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_228 :
    b6r3a_05b_odBoxOk 2
      ⟨1499, 1500, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_229 :
    b6r3a_05b_odBoxOk 2
      ⟨1500, 1501, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_230 :
    b6r3a_05b_odBoxOk 2
      ⟨1501, 1502, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_231 :
    b6r3a_05b_odBoxOk 2
      ⟨1502, 1503, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_232 :
    b6r3a_05b_odBoxOk 2
      ⟨1503, 1504, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_233 :
    b6r3a_05b_odBoxOk 2
      ⟨1504, 1505, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_234 :
    b6r3a_05b_odBoxOk 2
      ⟨1505, 1506, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_235 :
    b6r3a_05b_odBoxOk 2
      ⟨753, 754, 128, 43, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_236 :
    b6r3a_05b_odBoxOk 2
      ⟨754, 755, 128, 43, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_237 :
    b6r3a_05b_odBoxOk 2
      ⟨755, 756, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_238 :
    b6r3a_05b_odBoxOk 2
      ⟨756, 757, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_239 :
    b6r3a_05b_odBoxOk 2
      ⟨757, 758, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_240 :
    b6r3a_05b_odBoxOk 2
      ⟨758, 759, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_241 :
    b6r3a_05b_odBoxOk 2
      ⟨759, 760, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_242 :
    b6r3a_05b_odBoxOk 2
      ⟨760, 761, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_243 :
    b6r3a_05b_odBoxOk 2
      ⟨761, 762, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_244 :
    b6r3a_05b_odBoxOk 2
      ⟨762, 763, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_245 :
    b6r3a_05b_odBoxOk 2
      ⟨763, 764, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_246 :
    b6r3a_05b_odBoxOk 2
      ⟨764, 765, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_247 :
    b6r3a_05b_odBoxOk 2
      ⟨765, 766, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_248 :
    b6r3a_05b_odBoxOk 2
      ⟨766, 767, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_249 :
    b6r3a_05b_odBoxOk 2
      ⟨767, 768, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_250 :
    b6r3a_05b_odBoxOk 2
      ⟨768, 769, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_251 :
    b6r3a_05b_odBoxOk 2
      ⟨769, 770, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_252 :
    b6r3a_05b_odBoxOk 2
      ⟨770, 771, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_253 :
    b6r3a_05b_odBoxOk 2
      ⟨771, 772, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_254 :
    b6r3a_05b_odBoxOk 2
      ⟨772, 773, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_255 :
    b6r3a_05b_odBoxOk 2
      ⟨773, 774, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_256 :
    b6r3a_05b_odBoxOk 2
      ⟨387, 388, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_257 :
    b6r3a_05b_odBoxOk 2
      ⟨388, 389, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_258 :
    b6r3a_05b_odBoxOk 2
      ⟨389, 390, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_259 :
    b6r3a_05b_odBoxOk 2
      ⟨390, 391, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_260 :
    b6r3a_05b_odBoxOk 2
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_261 :
    b6r3a_05b_odBoxOk 2
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_262 :
    b6r3a_05b_odBoxOk 2
      ⟨393, 394, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_263 :
    b6r3a_05b_odBoxOk 2
      ⟨394, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_264 :
    b6r3a_05b_odBoxOk 2
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_265 :
    b6r3a_05b_odBoxOk 2
      ⟨396, 397, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_266 :
    b6r3a_05b_odBoxOk 2
      ⟨397, 398, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_267 :
    b6r3a_05b_odBoxOk 2
      ⟨398, 399, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_268 :
    b6r3a_05b_odBoxOk 2
      ⟨399, 400, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_269 :
    b6r3a_05b_odBoxOk 2
      ⟨400, 401, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_270 :
    b6r3a_05b_odBoxOk 2
      ⟨401, 402, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_271 :
    b6r3a_05b_odBoxOk 2
      ⟨402, 403, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_272 :
    b6r3a_05b_odBoxOk 2
      ⟨403, 404, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_273 :
    b6r3a_05b_odBoxOk 2
      ⟨404, 405, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_274 :
    b6r3a_05b_odBoxOk 2
      ⟨405, 406, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_275 :
    b6r3a_05b_odBoxOk 2
      ⟨406, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_276 :
    b6r3a_05b_odBoxOk 2
      ⟨407, 408, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_277 :
    b6r3a_05b_odBoxOk 2
      ⟨408, 409, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_278 :
    b6r3a_05b_odBoxOk 2
      ⟨409, 411, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_279 :
    b6r3a_05b_odBoxOk 2
      ⟨411, 413, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_280 :
    b6r3a_05b_odBoxOk 2
      ⟨413, 415, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_281 :
    b6r3a_05b_odBoxOk 2
      ⟨415, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_282 :
    b6r3a_05b_odBoxOk 2
      ⟨417, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_283 :
    b6r3a_05b_odBoxOk 2
      ⟨419, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_284 :
    b6r3a_05b_odBoxOk 2
      ⟨421, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_285 :
    b6r3a_05b_odBoxOk 2
      ⟨423, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_286 :
    b6r3a_05b_odBoxOk 2
      ⟨425, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_287 :
    b6r3a_05b_odBoxOk 2
      ⟨427, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_288 :
    b6r3a_05b_odBoxOk 2
      ⟨429, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_289 :
    b6r3a_05b_odBoxOk 2
      ⟨431, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_290 :
    b6r3a_05b_odBoxOk 2
      ⟨433, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_291 :
    b6r3a_05b_odBoxOk 2
      ⟨435, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_292 :
    b6r3a_05b_odBoxOk 2
      ⟨437, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_293 :
    b6r3a_05b_odBoxOk 2
      ⟨439, 441, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_294 :
    b6r3a_05b_odBoxOk 2
      ⟨441, 443, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_295 :
    b6r3a_05b_odBoxOk 2
      ⟨443, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_296 :
    b6r3a_05b_odBoxOk 2
      ⟨445, 447, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_297 :
    b6r3a_05b_odBoxOk 2
      ⟨447, 449, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_298 :
    b6r3a_05b_odBoxOk 2
      ⟨449, 453, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_299 :
    b6r3a_05b_odBoxOk 2
      ⟨453, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_300 :
    b6r3a_05b_odBoxOk 2
      ⟨457, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_301 :
    b6r3a_05b_odBoxOk 2
      ⟨461, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_302 :
    b6r3a_05b_odBoxOk 2
      ⟨465, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_303 :
    b6r3a_05b_odBoxOk 2
      ⟨469, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_304 :
    b6r3a_05b_odBoxOk 2
      ⟨473, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_305 :
    b6r3a_05b_odBoxOk 2
      ⟨477, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_306 :
    b6r3a_05b_odBoxOk 2
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_307 :
    b6r3a_05b_odBoxOk 2
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_308 :
    b6r3a_05b_odBoxOk 2
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_309 :
    b6r3a_05b_odBoxOk 2
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_310 :
    b6r3a_05b_odBoxOk 2
      ⟨497, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_311 :
    b6r3a_05b_odBoxOk 2
      ⟨501, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_312 :
    b6r3a_05b_odBoxOk 2
      ⟨505, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_313 :
    b6r3a_05b_odBoxOk 2
      ⟨509, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_314 :
    b6r3a_05b_odBoxOk 2
      ⟨513, 517, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_315 :
    b6r3a_05b_odBoxOk 2
      ⟨517, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_316 :
    b6r3a_05b_odBoxOk 2
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_317 :
    b6r3a_05b_odBoxOk 2
      ⟨525, 533, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_318 :
    b6r3a_05b_odBoxOk 2
      ⟨533, 541, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_319 :
    b6r3a_05b_odBoxOk 2
      ⟨541, 549, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_320 :
    b6r3a_05b_odBoxOk 2
      ⟨549, 557, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_321 :
    b6r3a_05b_odBoxOk 2
      ⟨557, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_322 :
    b6r3a_05b_odBoxOk 2
      ⟨565, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_323 :
    b6r3a_05b_odBoxOk 2
      ⟨573, 581, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_324 :
    b6r3a_05b_odBoxOk 2
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_325 :
    b6r3a_05b_odBoxOk 2
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_326 :
    b6r3a_05b_odBoxOk 2
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_327 :
    b6r3a_05b_odBoxOk 2
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_328 :
    b6r3a_05b_odBoxOk 2
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_329 :
    b6r3a_05b_odBoxOk 2
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_330 :
    b6r3a_05b_odBoxOk 2
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_331 :
    b6r3a_05b_odBoxOk 2
      ⟨637, 645, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_332 :
    b6r3a_05b_odBoxOk 2
      ⟨645, 653, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_333 :
    b6r3a_05b_odBoxOk 2
      ⟨653, 661, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_334 :
    b6r3a_05b_odBoxOk 2
      ⟨661, 669, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_335 :
    b6r3a_05b_odBoxOk 2
      ⟨669, 685, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_336 :
    b6r3a_05b_odBoxOk 2
      ⟨685, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_337 :
    b6r3a_05b_odBoxOk 2
      ⟨701, 717, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_338 :
    b6r3a_05b_odBoxOk 2
      ⟨717, 733, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_339 :
    b6r3a_05b_odBoxOk 2
      ⟨733, 749, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_340 :
    b6r3a_05b_odBoxOk 2
      ⟨749, 765, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_341 :
    b6r3a_05b_odBoxOk 2
      ⟨765, 781, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_342 :
    b6r3a_05b_odBoxOk 2
      ⟨781, 797, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_343 :
    b6r3a_05b_odBoxOk 2
      ⟨797, 813, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_344 :
    b6r3a_05b_odBoxOk 2
      ⟨813, 829, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_345 :
    b6r3a_05b_odBoxOk 2
      ⟨829, 845, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_346 :
    b6r3a_05b_odBoxOk 2
      ⟨845, 861, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_347 :
    b6r3a_05b_odBoxOk 2
      ⟨861, 877, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_348 :
    b6r3a_05b_odBoxOk 2
      ⟨877, 893, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_349 :
    b6r3a_05b_odBoxOk 2
      ⟨893, 909, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_350 :
    b6r3a_05b_odBoxOk 2
      ⟨909, 925, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_351 :
    b6r3a_05b_odBoxOk 2
      ⟨925, 941, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_352 :
    b6r3a_05b_odBoxOk 2
      ⟨941, 957, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_353 :
    b6r3a_05b_odBoxOk 2
      ⟨957, 989, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_354 :
    b6r3a_05b_odBoxOk 2
      ⟨989, 1021, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_355 :
    b6r3a_05b_odBoxOk 2
      ⟨1021, 1053, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_356 :
    b6r3a_05b_odBoxOk 2
      ⟨1053, 1085, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_357 :
    b6r3a_05b_odBoxOk 2
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_358 :
    b6r3a_05b_odBoxOk 2
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_359 :
    b6r3a_05b_odBoxOk 2
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_360 :
    b6r3a_05b_odBoxOk 2
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_361 :
    b6r3a_05b_odBoxOk 2
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_362 :
    b6r3a_05b_odBoxOk 2
      ⟨1245, 1277, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_363 :
    b6r3a_05b_odBoxOk 2
      ⟨1277, 1309, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_364 :
    b6r3a_05b_odBoxOk 2
      ⟨1309, 1341, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_365 :
    b6r3a_05b_odBoxOk 2
      ⟨1341, 1373, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_366 :
    b6r3a_05b_odBoxOk 2
      ⟨1373, 1405, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_367 :
    b6r3a_05b_odBoxOk 2
      ⟨1405, 1437, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_368 :
    b6r3a_05b_odBoxOk 2
      ⟨1437, 1469, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_369 :
    b6r3a_05b_odBoxOk 2
      ⟨1469, 1501, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_370 :
    b6r3a_05b_odBoxOk 2
      ⟨1501, 1533, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_371 :
    b6r3a_05b_odBoxOk 2
      ⟨1533, 1597, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_372 :
    b6r3a_05b_odBoxOk 2
      ⟨1597, 1661, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_373 :
    b6r3a_05b_odBoxOk 2
      ⟨1661, 1725, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_374 :
    b6r3a_05b_odBoxOk 2
      ⟨1725, 1789, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_375 :
    b6r3a_05b_odBoxOk 2
      ⟨1789, 1853, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_376 :
    b6r3a_05b_odBoxOk 2
      ⟨1853, 1917, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_377 :
    b6r3a_05b_odBoxOk 2
      ⟨1917, 1981, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_378 :
    b6r3a_05b_odBoxOk 2
      ⟨1981, 2045, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_379 :
    b6r3a_05b_odBoxOk 2
      ⟨2045, 2109, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_380 :
    b6r3a_05b_odBoxOk 2
      ⟨2109, 2173, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_381 :
    b6r3a_05b_odBoxOk 2
      ⟨2173, 2237, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_382 :
    b6r3a_05b_odBoxOk 2
      ⟨2237, 2301, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_383 :
    b6r3a_05b_odBoxOk 2
      ⟨2301, 2365, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_384 :
    b6r3a_05b_odBoxOk 2
      ⟨2365, 2429, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_385 :
    b6r3a_05b_odBoxOk 2
      ⟨2429, 2493, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_386 :
    b6r3a_05b_odBoxOk 2
      ⟨2493, 2557, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_387 :
    b6r3a_05b_odBoxOk 2
      ⟨2557, 2621, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_388 :
    b6r3a_05b_odBoxOk 2
      ⟨2621, 2685, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_389 :
    b6r3a_05b_odBoxOk 2
      ⟨2685, 2813, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_390 :
    b6r3a_05b_odBoxOk 2
      ⟨2813, 2941, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_391 :
    b6r3a_05b_odBoxOk 2
      ⟨2941, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      531 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      3 1 (b6r3a_05b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_59 <|
  hr
private theorem b6r3a_05b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      315 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      531 128 (b6r3a_05b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_119 <|
  hr
private theorem b6r3a_05b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      722 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      315 64 (b6r3a_05b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_179 <|
  hr
private theorem b6r3a_05b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      758 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      722 128 (b6r3a_05b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_239 <|
  hr
private theorem b6r3a_05b_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      457 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      758 128 (b6r3a_05b_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_299 <|
  hr
private theorem b6r3a_05b_od2_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      1181 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      457 64 (b6r3a_05b_od2_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_359 <|
  hr
private theorem b6r3a_05b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      1181 64 b6r3a_05b_od2_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od2_391 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_05b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 2
      48 1
      3 1 b6r3a_05b_od2_boxes = true :=
  b6r3a_05b_od2_ok_s0 <|
  b6r3a_05b_od2_ok_s1 <|
  b6r3a_05b_od2_ok_s2 <|
  b6r3a_05b_od2_ok_s3 <|
  b6r3a_05b_od2_ok_s4 <|
  b6r3a_05b_od2_ok_s5 <|
  b6r3a_05b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
