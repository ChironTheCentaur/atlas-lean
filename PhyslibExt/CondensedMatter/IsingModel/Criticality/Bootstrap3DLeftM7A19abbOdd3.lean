/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A19abbCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.20625,1.2075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7a_19abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_19abb_od3_0 :
    m7a_19abb_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_1 :
    m7a_19abb_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_2 :
    m7a_19abb_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_3 :
    m7a_19abb_odBoxOk 3
      ⟨67, 68, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_4 :
    m7a_19abb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_5 :
    m7a_19abb_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_6 :
    m7a_19abb_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_7 :
    m7a_19abb_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_8 :
    m7a_19abb_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_9 :
    m7a_19abb_odBoxOk 3
      ⟨141, 142, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_10 :
    m7a_19abb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_11 :
    m7a_19abb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_12 :
    m7a_19abb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_13 :
    m7a_19abb_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_14 :
    m7a_19abb_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_15 :
    m7a_19abb_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_16 :
    m7a_19abb_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_17 :
    m7a_19abb_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_18 :
    m7a_19abb_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_19 :
    m7a_19abb_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_20 :
    m7a_19abb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_21 :
    m7a_19abb_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_22 :
    m7a_19abb_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_23 :
    m7a_19abb_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_24 :
    m7a_19abb_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_25 :
    m7a_19abb_odBoxOk 3
      ⟨587, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_26 :
    m7a_19abb_odBoxOk 3
      ⟨589, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_27 :
    m7a_19abb_odBoxOk 3
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_28 :
    m7a_19abb_odBoxOk 3
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_29 :
    m7a_19abb_odBoxOk 3
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_30 :
    m7a_19abb_odBoxOk 3
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_31 :
    m7a_19abb_odBoxOk 3
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_32 :
    m7a_19abb_odBoxOk 3
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_33 :
    m7a_19abb_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_34 :
    m7a_19abb_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_35 :
    m7a_19abb_odBoxOk 3
      ⟨607, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_36 :
    m7a_19abb_odBoxOk 3
      ⟨611, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_37 :
    m7a_19abb_odBoxOk 3
      ⟨615, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_38 :
    m7a_19abb_odBoxOk 3
      ⟨619, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_39 :
    m7a_19abb_odBoxOk 3
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_40 :
    m7a_19abb_odBoxOk 3
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_41 :
    m7a_19abb_odBoxOk 3
      ⟨631, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_42 :
    m7a_19abb_odBoxOk 3
      ⟨635, 639, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_43 :
    m7a_19abb_odBoxOk 3
      ⟨639, 643, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_44 :
    m7a_19abb_odBoxOk 3
      ⟨643, 647, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_45 :
    m7a_19abb_odBoxOk 3
      ⟨647, 651, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_46 :
    m7a_19abb_odBoxOk 3
      ⟨651, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_47 :
    m7a_19abb_odBoxOk 3
      ⟨659, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_48 :
    m7a_19abb_odBoxOk 3
      ⟨667, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_49 :
    m7a_19abb_odBoxOk 3
      ⟨675, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_50 :
    m7a_19abb_odBoxOk 3
      ⟨683, 691, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_51 :
    m7a_19abb_odBoxOk 3
      ⟨691, 699, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_52 :
    m7a_19abb_odBoxOk 3
      ⟨699, 707, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_53 :
    m7a_19abb_odBoxOk 3
      ⟨707, 715, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_54 :
    m7a_19abb_odBoxOk 3
      ⟨715, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_55 :
    m7a_19abb_odBoxOk 3
      ⟨723, 731, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_56 :
    m7a_19abb_odBoxOk 3
      ⟨731, 739, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_57 :
    m7a_19abb_odBoxOk 3
      ⟨739, 747, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_58 :
    m7a_19abb_odBoxOk 3
      ⟨747, 755, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_59 :
    m7a_19abb_odBoxOk 3
      ⟨755, 763, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_60 :
    m7a_19abb_odBoxOk 3
      ⟨763, 771, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_61 :
    m7a_19abb_odBoxOk 3
      ⟨771, 779, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_62 :
    m7a_19abb_odBoxOk 3
      ⟨779, 787, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_63 :
    m7a_19abb_odBoxOk 3
      ⟨787, 795, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_64 :
    m7a_19abb_odBoxOk 3
      ⟨795, 803, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_65 :
    m7a_19abb_odBoxOk 3
      ⟨803, 811, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_66 :
    m7a_19abb_odBoxOk 3
      ⟨811, 819, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_67 :
    m7a_19abb_odBoxOk 3
      ⟨819, 827, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_68 :
    m7a_19abb_odBoxOk 3
      ⟨827, 835, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_69 :
    m7a_19abb_odBoxOk 3
      ⟨835, 843, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_70 :
    m7a_19abb_odBoxOk 3
      ⟨843, 851, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_71 :
    m7a_19abb_odBoxOk 3
      ⟨851, 859, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_72 :
    m7a_19abb_odBoxOk 3
      ⟨859, 867, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_73 :
    m7a_19abb_odBoxOk 3
      ⟨867, 875, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_74 :
    m7a_19abb_odBoxOk 3
      ⟨875, 883, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_75 :
    m7a_19abb_odBoxOk 3
      ⟨883, 891, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_76 :
    m7a_19abb_odBoxOk 3
      ⟨891, 899, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_77 :
    m7a_19abb_odBoxOk 3
      ⟨899, 907, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_78 :
    m7a_19abb_odBoxOk 3
      ⟨907, 915, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_79 :
    m7a_19abb_odBoxOk 3
      ⟨915, 923, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_80 :
    m7a_19abb_odBoxOk 3
      ⟨923, 931, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_81 :
    m7a_19abb_odBoxOk 3
      ⟨931, 939, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_82 :
    m7a_19abb_odBoxOk 3
      ⟨939, 947, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_83 :
    m7a_19abb_odBoxOk 3
      ⟨947, 955, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_84 :
    m7a_19abb_odBoxOk 3
      ⟨955, 963, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_85 :
    m7a_19abb_odBoxOk 3
      ⟨963, 971, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_86 :
    m7a_19abb_odBoxOk 3
      ⟨971, 979, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_87 :
    m7a_19abb_odBoxOk 3
      ⟨979, 987, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_88 :
    m7a_19abb_odBoxOk 3
      ⟨987, 995, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_89 :
    m7a_19abb_odBoxOk 3
      ⟨995, 1003, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_90 :
    m7a_19abb_odBoxOk 3
      ⟨1003, 1011, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_91 :
    m7a_19abb_odBoxOk 3
      ⟨1011, 1019, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_92 :
    m7a_19abb_odBoxOk 3
      ⟨1019, 1027, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_93 :
    m7a_19abb_odBoxOk 3
      ⟨1027, 1035, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_94 :
    m7a_19abb_odBoxOk 3
      ⟨1035, 1043, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_95 :
    m7a_19abb_odBoxOk 3
      ⟨1043, 1051, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_96 :
    m7a_19abb_odBoxOk 3
      ⟨1051, 1059, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_97 :
    m7a_19abb_odBoxOk 3
      ⟨1059, 1067, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_98 :
    m7a_19abb_odBoxOk 3
      ⟨1067, 1075, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_99 :
    m7a_19abb_odBoxOk 3
      ⟨1075, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_100 :
    m7a_19abb_odBoxOk 3
      ⟨1083, 1091, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_101 :
    m7a_19abb_odBoxOk 3
      ⟨1091, 1099, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_102 :
    m7a_19abb_odBoxOk 3
      ⟨1099, 1107, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_103 :
    m7a_19abb_odBoxOk 3
      ⟨1107, 1115, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_104 :
    m7a_19abb_odBoxOk 3
      ⟨1115, 1131, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_105 :
    m7a_19abb_odBoxOk 3
      ⟨1131, 1147, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_106 :
    m7a_19abb_odBoxOk 3
      ⟨1147, 1163, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_107 :
    m7a_19abb_odBoxOk 3
      ⟨1163, 1179, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_108 :
    m7a_19abb_odBoxOk 3
      ⟨1179, 1195, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_109 :
    m7a_19abb_odBoxOk 3
      ⟨1195, 1211, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_110 :
    m7a_19abb_odBoxOk 3
      ⟨1211, 1227, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_111 :
    m7a_19abb_odBoxOk 3
      ⟨1227, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_112 :
    m7a_19abb_odBoxOk 3
      ⟨1243, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_113 :
    m7a_19abb_odBoxOk 3
      ⟨1259, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_114 :
    m7a_19abb_odBoxOk 3
      ⟨1275, 1291, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_115 :
    m7a_19abb_odBoxOk 3
      ⟨1291, 1307, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_116 :
    m7a_19abb_odBoxOk 3
      ⟨1307, 1323, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_117 :
    m7a_19abb_odBoxOk 3
      ⟨1323, 1355, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_118 :
    m7a_19abb_odBoxOk 3
      ⟨1355, 1387, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_119 :
    m7a_19abb_odBoxOk 3
      ⟨1387, 1419, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_120 :
    m7a_19abb_odBoxOk 3
      ⟨1419, 1451, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_121 :
    m7a_19abb_odBoxOk 3
      ⟨1451, 1483, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_122 :
    m7a_19abb_odBoxOk 3
      ⟨1483, 1515, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_123 :
    m7a_19abb_odBoxOk 3
      ⟨1515, 1547, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_124 :
    m7a_19abb_odBoxOk 3
      ⟨1547, 1579, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_125 :
    m7a_19abb_odBoxOk 3
      ⟨1579, 1611, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_126 :
    m7a_19abb_odBoxOk 3
      ⟨1611, 1643, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_127 :
    m7a_19abb_odBoxOk 3
      ⟨1643, 1675, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_128 :
    m7a_19abb_odBoxOk 3
      ⟨1675, 1707, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_129 :
    m7a_19abb_odBoxOk 3
      ⟨1707, 1739, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_130 :
    m7a_19abb_odBoxOk 3
      ⟨1739, 1803, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_131 :
    m7a_19abb_odBoxOk 3
      ⟨1803, 1867, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_132 :
    m7a_19abb_odBoxOk 3
      ⟨1867, 1931, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_133 :
    m7a_19abb_odBoxOk 3
      ⟨1931, 1995, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_134 :
    m7a_19abb_odBoxOk 3
      ⟨1995, 2059, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_135 :
    m7a_19abb_odBoxOk 3
      ⟨2059, 2123, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_136 :
    m7a_19abb_odBoxOk 3
      ⟨2123, 2187, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_137 :
    m7a_19abb_odBoxOk 3
      ⟨2187, 2251, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_138 :
    m7a_19abb_odBoxOk 3
      ⟨2251, 2315, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_139 :
    m7a_19abb_odBoxOk 3
      ⟨2315, 2379, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_140 :
    m7a_19abb_odBoxOk 3
      ⟨2379, 2443, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_141 :
    m7a_19abb_odBoxOk 3
      ⟨2443, 2507, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_142 :
    m7a_19abb_odBoxOk 3
      ⟨2507, 2635, 128, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_143 :
    m7a_19abb_odBoxOk 3
      ⟨2635, 2763, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_144 :
    m7a_19abb_odBoxOk 3
      ⟨2763, 2891, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_145 :
    m7a_19abb_odBoxOk 3
      ⟨2891, 3019, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_146 :
    m7a_19abb_odBoxOk 3
      ⟨3019, 3147, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_147 :
    m7a_19abb_odBoxOk 3
      ⟨3147, 3275, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_148 :
    m7a_19abb_odBoxOk 3
      ⟨3275, 3403, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_149 :
    m7a_19abb_odBoxOk 3
      ⟨3403, 3531, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_150 :
    m7a_19abb_odBoxOk 3
      ⟨3531, 3659, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_151 :
    m7a_19abb_odBoxOk 3
      ⟨3659, 3787, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_152 :
    m7a_19abb_odBoxOk 3
      ⟨3787, 3915, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_153 :
    m7a_19abb_odBoxOk 3
      ⟨3915, 4043, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_154 :
    m7a_19abb_odBoxOk 3
      ⟨4043, 4171, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_155 :
    m7a_19abb_odBoxOk 3
      ⟨4171, 4427, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_156 :
    m7a_19abb_odBoxOk 3
      ⟨4427, 4683, 128, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_157 :
    m7a_19abb_odBoxOk 3
      ⟨4683, 4939, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_158 :
    m7a_19abb_odBoxOk 3
      ⟨4939, 5195, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_159 :
    m7a_19abb_odBoxOk 3
      ⟨5195, 5451, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_160 :
    m7a_19abb_odBoxOk 3
      ⟨5451, 5707, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_161 :
    m7a_19abb_odBoxOk 3
      ⟨11414, 11851, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_162 :
    m7a_19abb_odBoxOk 3
      ⟨11851, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19abb_pPos m7a_19abb_pNeg m7a_19abb_pPosCol m7a_19abb_pNegCol
      2057 2060 4825 4830 4000 3
      48 1
      763 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19abb_pPos m7a_19abb_pNeg m7a_19abb_pPosCol m7a_19abb_pNegCol
      2057 2060 4825 4830 4000 3
      48 1
      4 1 (m7a_19abb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_59 <|
  hr
private theorem m7a_19abb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19abb_pPos m7a_19abb_pNeg m7a_19abb_pPosCol m7a_19abb_pNegCol
      2057 2060 4825 4830 4000 3
      48 1
      1419 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19abb_pPos m7a_19abb_pNeg m7a_19abb_pPosCol m7a_19abb_pNegCol
      2057 2060 4825 4830 4000 3
      48 1
      763 128 (m7a_19abb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_119 <|
  hr
private theorem m7a_19abb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19abb_pPos m7a_19abb_pNeg m7a_19abb_pPosCol m7a_19abb_pNegCol
      2057 2060 4825 4830 4000 3
      48 1
      1419 128 m7a_19abb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od3_162 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_19abb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19abb_pPos m7a_19abb_pNeg m7a_19abb_pPosCol m7a_19abb_pNegCol
      2057 2060 4825 4830 4000 3
      48 1
      4 1 m7a_19abb_od3_boxes = true :=
  m7a_19abb_od3_ok_s0 <|
  m7a_19abb_od3_ok_s1 <|
  m7a_19abb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
