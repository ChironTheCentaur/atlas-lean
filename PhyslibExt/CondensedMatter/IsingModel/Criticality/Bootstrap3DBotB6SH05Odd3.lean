/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH05Core

/-!
# Mixed Odd Chunk 3 for `[0.51735,0.5177]x[1.39725,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6sh_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_05_od3_0 :
    b6sh_05_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_1 :
    b6sh_05_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_2 :
    b6sh_05_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_3 :
    b6sh_05_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_4 :
    b6sh_05_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_5 :
    b6sh_05_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_6 :
    b6sh_05_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_7 :
    b6sh_05_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_8 :
    b6sh_05_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_9 :
    b6sh_05_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_10 :
    b6sh_05_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_11 :
    b6sh_05_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_12 :
    b6sh_05_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_13 :
    b6sh_05_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_14 :
    b6sh_05_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_15 :
    b6sh_05_odBoxOk 3
      ⟨143, 144, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_16 :
    b6sh_05_odBoxOk 3
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_17 :
    b6sh_05_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_18 :
    b6sh_05_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_19 :
    b6sh_05_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_20 :
    b6sh_05_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_21 :
    b6sh_05_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_22 :
    b6sh_05_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_23 :
    b6sh_05_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_24 :
    b6sh_05_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_25 :
    b6sh_05_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_26 :
    b6sh_05_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_27 :
    b6sh_05_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_28 :
    b6sh_05_odBoxOk 3
      ⟨589, 590, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_29 :
    b6sh_05_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_30 :
    b6sh_05_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_31 :
    b6sh_05_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_32 :
    b6sh_05_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_33 :
    b6sh_05_odBoxOk 3
      ⟨1184, 1185, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_34 :
    b6sh_05_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_35 :
    b6sh_05_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_36 :
    b6sh_05_odBoxOk 3
      ⟨1187, 1188, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_37 :
    b6sh_05_odBoxOk 3
      ⟨1188, 1189, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_38 :
    b6sh_05_odBoxOk 3
      ⟨1189, 1190, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_39 :
    b6sh_05_odBoxOk 3
      ⟨1190, 1191, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_40 :
    b6sh_05_odBoxOk 3
      ⟨1191, 1192, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_41 :
    b6sh_05_odBoxOk 3
      ⟨1192, 1193, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_42 :
    b6sh_05_odBoxOk 3
      ⟨1193, 1194, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_43 :
    b6sh_05_odBoxOk 3
      ⟨1194, 1195, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_44 :
    b6sh_05_odBoxOk 3
      ⟨1195, 1196, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_45 :
    b6sh_05_odBoxOk 3
      ⟨598, 599, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_46 :
    b6sh_05_odBoxOk 3
      ⟨599, 600, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_47 :
    b6sh_05_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_48 :
    b6sh_05_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_49 :
    b6sh_05_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_50 :
    b6sh_05_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_51 :
    b6sh_05_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_52 :
    b6sh_05_odBoxOk 3
      ⟨605, 607, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_53 :
    b6sh_05_odBoxOk 3
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_54 :
    b6sh_05_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_55 :
    b6sh_05_odBoxOk 3
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_56 :
    b6sh_05_odBoxOk 3
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_57 :
    b6sh_05_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_58 :
    b6sh_05_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_59 :
    b6sh_05_odBoxOk 3
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_60 :
    b6sh_05_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_61 :
    b6sh_05_odBoxOk 3
      ⟨623, 627, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_62 :
    b6sh_05_odBoxOk 3
      ⟨627, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_63 :
    b6sh_05_odBoxOk 3
      ⟨631, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_64 :
    b6sh_05_odBoxOk 3
      ⟨635, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_65 :
    b6sh_05_odBoxOk 3
      ⟨639, 643, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_66 :
    b6sh_05_odBoxOk 3
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_67 :
    b6sh_05_odBoxOk 3
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_68 :
    b6sh_05_odBoxOk 3
      ⟨651, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_69 :
    b6sh_05_odBoxOk 3
      ⟨655, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_70 :
    b6sh_05_odBoxOk 3
      ⟨659, 663, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_71 :
    b6sh_05_odBoxOk 3
      ⟨663, 667, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_72 :
    b6sh_05_odBoxOk 3
      ⟨667, 675, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_73 :
    b6sh_05_odBoxOk 3
      ⟨675, 683, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_74 :
    b6sh_05_odBoxOk 3
      ⟨683, 691, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_75 :
    b6sh_05_odBoxOk 3
      ⟨691, 699, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_76 :
    b6sh_05_odBoxOk 3
      ⟨699, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_77 :
    b6sh_05_odBoxOk 3
      ⟨707, 715, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_78 :
    b6sh_05_odBoxOk 3
      ⟨715, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_79 :
    b6sh_05_odBoxOk 3
      ⟨723, 731, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_80 :
    b6sh_05_odBoxOk 3
      ⟨731, 739, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_81 :
    b6sh_05_odBoxOk 3
      ⟨739, 747, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_82 :
    b6sh_05_odBoxOk 3
      ⟨747, 755, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_83 :
    b6sh_05_odBoxOk 3
      ⟨755, 763, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_84 :
    b6sh_05_odBoxOk 3
      ⟨763, 771, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_85 :
    b6sh_05_odBoxOk 3
      ⟨771, 779, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_86 :
    b6sh_05_odBoxOk 3
      ⟨779, 787, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_87 :
    b6sh_05_odBoxOk 3
      ⟨787, 795, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_88 :
    b6sh_05_odBoxOk 3
      ⟨795, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_89 :
    b6sh_05_odBoxOk 3
      ⟨803, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_90 :
    b6sh_05_odBoxOk 3
      ⟨811, 819, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_91 :
    b6sh_05_odBoxOk 3
      ⟨819, 827, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_92 :
    b6sh_05_odBoxOk 3
      ⟨827, 835, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_93 :
    b6sh_05_odBoxOk 3
      ⟨835, 843, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_94 :
    b6sh_05_odBoxOk 3
      ⟨843, 851, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_95 :
    b6sh_05_odBoxOk 3
      ⟨851, 859, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_96 :
    b6sh_05_odBoxOk 3
      ⟨859, 867, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_97 :
    b6sh_05_odBoxOk 3
      ⟨867, 875, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_98 :
    b6sh_05_odBoxOk 3
      ⟨875, 883, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_99 :
    b6sh_05_odBoxOk 3
      ⟨883, 891, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_100 :
    b6sh_05_odBoxOk 3
      ⟨891, 899, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_101 :
    b6sh_05_odBoxOk 3
      ⟨899, 907, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_102 :
    b6sh_05_odBoxOk 3
      ⟨907, 915, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_103 :
    b6sh_05_odBoxOk 3
      ⟨915, 923, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_104 :
    b6sh_05_odBoxOk 3
      ⟨923, 931, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_105 :
    b6sh_05_odBoxOk 3
      ⟨931, 939, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_106 :
    b6sh_05_odBoxOk 3
      ⟨939, 947, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_107 :
    b6sh_05_odBoxOk 3
      ⟨947, 955, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_108 :
    b6sh_05_odBoxOk 3
      ⟨955, 959, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_109 :
    b6sh_05_odBoxOk 3
      ⟨959, 963, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_110 :
    b6sh_05_odBoxOk 3
      ⟨963, 967, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_111 :
    b6sh_05_odBoxOk 3
      ⟨967, 971, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_112 :
    b6sh_05_odBoxOk 3
      ⟨971, 975, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_113 :
    b6sh_05_odBoxOk 3
      ⟨975, 979, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_114 :
    b6sh_05_odBoxOk 3
      ⟨979, 983, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_115 :
    b6sh_05_odBoxOk 3
      ⟨983, 987, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_116 :
    b6sh_05_odBoxOk 3
      ⟨987, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_117 :
    b6sh_05_odBoxOk 3
      ⟨991, 995, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_118 :
    b6sh_05_odBoxOk 3
      ⟨995, 999, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_119 :
    b6sh_05_odBoxOk 3
      ⟨999, 1003, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_120 :
    b6sh_05_odBoxOk 3
      ⟨1003, 1007, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_121 :
    b6sh_05_odBoxOk 3
      ⟨1007, 1009, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_122 :
    b6sh_05_odBoxOk 3
      ⟨1009, 1011, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_123 :
    b6sh_05_odBoxOk 3
      ⟨1011, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_124 :
    b6sh_05_odBoxOk 3
      ⟨1013, 1015, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_125 :
    b6sh_05_odBoxOk 3
      ⟨1015, 1017, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_126 :
    b6sh_05_odBoxOk 3
      ⟨1017, 1019, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_127 :
    b6sh_05_odBoxOk 3
      ⟨1019, 1021, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_128 :
    b6sh_05_odBoxOk 3
      ⟨1021, 1023, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_129 :
    b6sh_05_odBoxOk 3
      ⟨1023, 1025, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_130 :
    b6sh_05_odBoxOk 3
      ⟨1025, 1027, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_131 :
    b6sh_05_odBoxOk 3
      ⟨1027, 1029, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_132 :
    b6sh_05_odBoxOk 3
      ⟨1029, 1031, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_133 :
    b6sh_05_odBoxOk 3
      ⟨1031, 1033, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_134 :
    b6sh_05_odBoxOk 3
      ⟨1033, 1035, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_135 :
    b6sh_05_odBoxOk 3
      ⟨1035, 1037, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_136 :
    b6sh_05_odBoxOk 3
      ⟨1037, 1039, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_137 :
    b6sh_05_odBoxOk 3
      ⟨1039, 1041, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_138 :
    b6sh_05_odBoxOk 3
      ⟨1041, 1043, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_139 :
    b6sh_05_odBoxOk 3
      ⟨1043, 1045, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_140 :
    b6sh_05_odBoxOk 3
      ⟨1045, 1047, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_141 :
    b6sh_05_odBoxOk 3
      ⟨1047, 1049, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_142 :
    b6sh_05_odBoxOk 3
      ⟨1049, 1051, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_143 :
    b6sh_05_odBoxOk 3
      ⟨1051, 1055, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_144 :
    b6sh_05_odBoxOk 3
      ⟨1055, 1059, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_145 :
    b6sh_05_odBoxOk 3
      ⟨1059, 1063, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_146 :
    b6sh_05_odBoxOk 3
      ⟨1063, 1067, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_147 :
    b6sh_05_odBoxOk 3
      ⟨1067, 1071, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_148 :
    b6sh_05_odBoxOk 3
      ⟨1071, 1075, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_149 :
    b6sh_05_odBoxOk 3
      ⟨1075, 1079, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_150 :
    b6sh_05_odBoxOk 3
      ⟨1079, 1083, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_151 :
    b6sh_05_odBoxOk 3
      ⟨1083, 1087, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_152 :
    b6sh_05_odBoxOk 3
      ⟨1087, 1095, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_153 :
    b6sh_05_odBoxOk 3
      ⟨1095, 1103, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_154 :
    b6sh_05_odBoxOk 3
      ⟨1103, 1111, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_155 :
    b6sh_05_odBoxOk 3
      ⟨1111, 1119, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_156 :
    b6sh_05_odBoxOk 3
      ⟨1119, 1127, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_157 :
    b6sh_05_odBoxOk 3
      ⟨1127, 1135, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_158 :
    b6sh_05_odBoxOk 3
      ⟨1135, 1143, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_159 :
    b6sh_05_odBoxOk 3
      ⟨1143, 1151, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_160 :
    b6sh_05_odBoxOk 3
      ⟨1151, 1159, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_161 :
    b6sh_05_odBoxOk 3
      ⟨1159, 1167, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_162 :
    b6sh_05_odBoxOk 3
      ⟨1167, 1175, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_163 :
    b6sh_05_odBoxOk 3
      ⟨1175, 1191, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_164 :
    b6sh_05_odBoxOk 3
      ⟨1191, 1207, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_165 :
    b6sh_05_odBoxOk 3
      ⟨1207, 1223, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_166 :
    b6sh_05_odBoxOk 3
      ⟨1223, 1239, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_167 :
    b6sh_05_odBoxOk 3
      ⟨1239, 1255, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_168 :
    b6sh_05_odBoxOk 3
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_169 :
    b6sh_05_odBoxOk 3
      ⟨1271, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_170 :
    b6sh_05_odBoxOk 3
      ⟨1287, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_171 :
    b6sh_05_odBoxOk 3
      ⟨1303, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_172 :
    b6sh_05_odBoxOk 3
      ⟨1319, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_173 :
    b6sh_05_odBoxOk 3
      ⟨1335, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_174 :
    b6sh_05_odBoxOk 3
      ⟨1351, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_175 :
    b6sh_05_odBoxOk 3
      ⟨1367, 1383, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_176 :
    b6sh_05_odBoxOk 3
      ⟨1383, 1415, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_177 :
    b6sh_05_odBoxOk 3
      ⟨1415, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_178 :
    b6sh_05_odBoxOk 3
      ⟨1447, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_179 :
    b6sh_05_odBoxOk 3
      ⟨1479, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_180 :
    b6sh_05_odBoxOk 3
      ⟨1511, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_181 :
    b6sh_05_odBoxOk 3
      ⟨1543, 1575, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_182 :
    b6sh_05_odBoxOk 3
      ⟨1575, 1607, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_183 :
    b6sh_05_odBoxOk 3
      ⟨1607, 1639, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_184 :
    b6sh_05_odBoxOk 3
      ⟨1639, 1671, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_185 :
    b6sh_05_odBoxOk 3
      ⟨1671, 1703, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_186 :
    b6sh_05_odBoxOk 3
      ⟨1703, 1735, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_187 :
    b6sh_05_odBoxOk 3
      ⟨1735, 1767, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_188 :
    b6sh_05_odBoxOk 3
      ⟨1767, 1799, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_189 :
    b6sh_05_odBoxOk 3
      ⟨1799, 1863, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_190 :
    b6sh_05_odBoxOk 3
      ⟨1863, 1927, 128, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_191 :
    b6sh_05_odBoxOk 3
      ⟨1927, 1991, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_192 :
    b6sh_05_odBoxOk 3
      ⟨1991, 2055, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_193 :
    b6sh_05_odBoxOk 3
      ⟨2055, 2119, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_194 :
    b6sh_05_odBoxOk 3
      ⟨2119, 2183, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_195 :
    b6sh_05_odBoxOk 3
      ⟨2183, 2247, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_196 :
    b6sh_05_odBoxOk 3
      ⟨2247, 2311, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_197 :
    b6sh_05_odBoxOk 3
      ⟨2311, 2375, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_198 :
    b6sh_05_odBoxOk 3
      ⟨2375, 2439, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_199 :
    b6sh_05_odBoxOk 3
      ⟨2439, 2503, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_200 :
    b6sh_05_odBoxOk 3
      ⟨2503, 2567, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_201 :
    b6sh_05_odBoxOk 3
      ⟨2567, 2631, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_202 :
    b6sh_05_odBoxOk 3
      ⟨2631, 2759, 128, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_203 :
    b6sh_05_odBoxOk 3
      ⟨2759, 2887, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_204 :
    b6sh_05_odBoxOk 3
      ⟨2887, 3015, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_205 :
    b6sh_05_odBoxOk 3
      ⟨3015, 3143, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_206 :
    b6sh_05_odBoxOk 3
      ⟨3143, 3271, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_207 :
    b6sh_05_odBoxOk 3
      ⟨3271, 3399, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_208 :
    b6sh_05_odBoxOk 3
      ⟨3399, 3527, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_209 :
    b6sh_05_odBoxOk 3
      ⟨3527, 3655, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_210 :
    b6sh_05_odBoxOk 3
      ⟨3655, 3783, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_211 :
    b6sh_05_odBoxOk 3
      ⟨3783, 3911, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_212 :
    b6sh_05_odBoxOk 3
      ⟨3911, 4039, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_213 :
    b6sh_05_odBoxOk 3
      ⟨4039, 4167, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_214 :
    b6sh_05_odBoxOk 3
      ⟨4167, 4295, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_215 :
    b6sh_05_odBoxOk 3
      ⟨4295, 4423, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_216 :
    b6sh_05_odBoxOk 3
      ⟨4423, 4679, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_217 :
    b6sh_05_odBoxOk 3
      ⟨4679, 4935, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_218 :
    b6sh_05_odBoxOk 3
      ⟨4935, 5191, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_219 :
    b6sh_05_odBoxOk 3
      ⟨5191, 5447, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_220 :
    b6sh_05_odBoxOk 3
      ⟨5447, 5703, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_221 :
    b6sh_05_odBoxOk 3
      ⟨11406, 11847, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_222 :
    b6sh_05_odBoxOk 3
      ⟨11847, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_05_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 3
      48 1
      621 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 3
      48 1
      4 1 (b6sh_05_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_59 <|
  hr
private theorem b6sh_05_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 3
      48 1
      1003 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 3
      48 1
      621 128 (b6sh_05_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_119 <|
  hr
private theorem b6sh_05_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 3
      48 1
      1511 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 3
      48 1
      1003 128 (b6sh_05_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_179 <|
  hr
private theorem b6sh_05_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 3
      48 1
      1511 128 b6sh_05_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_05_od3_222 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_05_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_05_pPos b6sh_05_pNeg b6sh_05_pPosCol b6sh_05_pNegCol
      10347 10354 27945 27950 20000 3
      48 1
      4 1 b6sh_05_od3_boxes = true :=
  b6sh_05_od3_ok_s0 <|
  b6sh_05_od3_ok_s1 <|
  b6sh_05_od3_ok_s2 <|
  b6sh_05_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
