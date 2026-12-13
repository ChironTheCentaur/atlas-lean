/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102baCore

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.518225]x[1.3965,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r1_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02ba_od3_0 :
    b6r1_02ba_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_1 :
    b6r1_02ba_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_2 :
    b6r1_02ba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_3 :
    b6r1_02ba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_4 :
    b6r1_02ba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_5 :
    b6r1_02ba_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_6 :
    b6r1_02ba_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_7 :
    b6r1_02ba_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_8 :
    b6r1_02ba_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_9 :
    b6r1_02ba_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_10 :
    b6r1_02ba_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_11 :
    b6r1_02ba_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_12 :
    b6r1_02ba_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_13 :
    b6r1_02ba_odBoxOk 3
      ⟨141, 142, 32, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_14 :
    b6r1_02ba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_15 :
    b6r1_02ba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_16 :
    b6r1_02ba_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_17 :
    b6r1_02ba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_18 :
    b6r1_02ba_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_19 :
    b6r1_02ba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_20 :
    b6r1_02ba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_21 :
    b6r1_02ba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_22 :
    b6r1_02ba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_23 :
    b6r1_02ba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_24 :
    b6r1_02ba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_25 :
    b6r1_02ba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_26 :
    b6r1_02ba_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_27 :
    b6r1_02ba_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_28 :
    b6r1_02ba_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_29 :
    b6r1_02ba_odBoxOk 3
      ⟨587, 588, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_30 :
    b6r1_02ba_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_31 :
    b6r1_02ba_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_32 :
    b6r1_02ba_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_33 :
    b6r1_02ba_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_34 :
    b6r1_02ba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_35 :
    b6r1_02ba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_36 :
    b6r1_02ba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_37 :
    b6r1_02ba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_38 :
    b6r1_02ba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_39 :
    b6r1_02ba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_40 :
    b6r1_02ba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_41 :
    b6r1_02ba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_42 :
    b6r1_02ba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_43 :
    b6r1_02ba_odBoxOk 3
      ⟨1189, 1190, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_44 :
    b6r1_02ba_odBoxOk 3
      ⟨1190, 1191, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_45 :
    b6r1_02ba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_46 :
    b6r1_02ba_odBoxOk 3
      ⟨1192, 1193, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_47 :
    b6r1_02ba_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_48 :
    b6r1_02ba_odBoxOk 3
      ⟨1194, 1195, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_49 :
    b6r1_02ba_odBoxOk 3
      ⟨1195, 1196, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_50 :
    b6r1_02ba_odBoxOk 3
      ⟨1196, 1197, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_51 :
    b6r1_02ba_odBoxOk 3
      ⟨1197, 1198, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_52 :
    b6r1_02ba_odBoxOk 3
      ⟨1198, 1199, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_53 :
    b6r1_02ba_odBoxOk 3
      ⟨1199, 1200, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_54 :
    b6r1_02ba_odBoxOk 3
      ⟨600, 601, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_55 :
    b6r1_02ba_odBoxOk 3
      ⟨601, 602, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_56 :
    b6r1_02ba_odBoxOk 3
      ⟨602, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_57 :
    b6r1_02ba_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_58 :
    b6r1_02ba_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_59 :
    b6r1_02ba_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_60 :
    b6r1_02ba_odBoxOk 3
      ⟨606, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_61 :
    b6r1_02ba_odBoxOk 3
      ⟨607, 608, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_62 :
    b6r1_02ba_odBoxOk 3
      ⟨608, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_63 :
    b6r1_02ba_odBoxOk 3
      ⟨609, 610, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_64 :
    b6r1_02ba_odBoxOk 3
      ⟨610, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_65 :
    b6r1_02ba_odBoxOk 3
      ⟨611, 613, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_66 :
    b6r1_02ba_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_67 :
    b6r1_02ba_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_68 :
    b6r1_02ba_odBoxOk 3
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_69 :
    b6r1_02ba_odBoxOk 3
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_70 :
    b6r1_02ba_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_71 :
    b6r1_02ba_odBoxOk 3
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_72 :
    b6r1_02ba_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_73 :
    b6r1_02ba_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_74 :
    b6r1_02ba_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_75 :
    b6r1_02ba_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_76 :
    b6r1_02ba_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_77 :
    b6r1_02ba_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_78 :
    b6r1_02ba_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_79 :
    b6r1_02ba_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_80 :
    b6r1_02ba_odBoxOk 3
      ⟨641, 645, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_81 :
    b6r1_02ba_odBoxOk 3
      ⟨645, 649, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_82 :
    b6r1_02ba_odBoxOk 3
      ⟨649, 653, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_83 :
    b6r1_02ba_odBoxOk 3
      ⟨653, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_84 :
    b6r1_02ba_odBoxOk 3
      ⟨657, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_85 :
    b6r1_02ba_odBoxOk 3
      ⟨661, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_86 :
    b6r1_02ba_odBoxOk 3
      ⟨665, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_87 :
    b6r1_02ba_odBoxOk 3
      ⟨669, 673, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_88 :
    b6r1_02ba_odBoxOk 3
      ⟨673, 677, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_89 :
    b6r1_02ba_odBoxOk 3
      ⟨677, 681, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_90 :
    b6r1_02ba_odBoxOk 3
      ⟨681, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_91 :
    b6r1_02ba_odBoxOk 3
      ⟨685, 689, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_92 :
    b6r1_02ba_odBoxOk 3
      ⟨689, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_93 :
    b6r1_02ba_odBoxOk 3
      ⟨693, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_94 :
    b6r1_02ba_odBoxOk 3
      ⟨697, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_95 :
    b6r1_02ba_odBoxOk 3
      ⟨701, 705, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_96 :
    b6r1_02ba_odBoxOk 3
      ⟨705, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_97 :
    b6r1_02ba_odBoxOk 3
      ⟨709, 713, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_98 :
    b6r1_02ba_odBoxOk 3
      ⟨713, 717, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_99 :
    b6r1_02ba_odBoxOk 3
      ⟨717, 721, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_100 :
    b6r1_02ba_odBoxOk 3
      ⟨721, 725, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_101 :
    b6r1_02ba_odBoxOk 3
      ⟨725, 729, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_102 :
    b6r1_02ba_odBoxOk 3
      ⟨729, 733, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_103 :
    b6r1_02ba_odBoxOk 3
      ⟨733, 737, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_104 :
    b6r1_02ba_odBoxOk 3
      ⟨737, 741, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_105 :
    b6r1_02ba_odBoxOk 3
      ⟨741, 745, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_106 :
    b6r1_02ba_odBoxOk 3
      ⟨745, 749, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_107 :
    b6r1_02ba_odBoxOk 3
      ⟨749, 753, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_108 :
    b6r1_02ba_odBoxOk 3
      ⟨753, 757, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_109 :
    b6r1_02ba_odBoxOk 3
      ⟨757, 761, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_110 :
    b6r1_02ba_odBoxOk 3
      ⟨761, 765, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_111 :
    b6r1_02ba_odBoxOk 3
      ⟨765, 769, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_112 :
    b6r1_02ba_odBoxOk 3
      ⟨769, 773, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_113 :
    b6r1_02ba_odBoxOk 3
      ⟨773, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_114 :
    b6r1_02ba_odBoxOk 3
      ⟨777, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_115 :
    b6r1_02ba_odBoxOk 3
      ⟨781, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_116 :
    b6r1_02ba_odBoxOk 3
      ⟨785, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_117 :
    b6r1_02ba_odBoxOk 3
      ⟨789, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_118 :
    b6r1_02ba_odBoxOk 3
      ⟨793, 797, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_119 :
    b6r1_02ba_odBoxOk 3
      ⟨797, 801, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_120 :
    b6r1_02ba_odBoxOk 3
      ⟨801, 805, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_121 :
    b6r1_02ba_odBoxOk 3
      ⟨805, 809, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_122 :
    b6r1_02ba_odBoxOk 3
      ⟨809, 813, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_123 :
    b6r1_02ba_odBoxOk 3
      ⟨813, 817, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_124 :
    b6r1_02ba_odBoxOk 3
      ⟨817, 821, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_125 :
    b6r1_02ba_odBoxOk 3
      ⟨821, 825, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_126 :
    b6r1_02ba_odBoxOk 3
      ⟨825, 829, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_127 :
    b6r1_02ba_odBoxOk 3
      ⟨829, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_128 :
    b6r1_02ba_odBoxOk 3
      ⟨831, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_129 :
    b6r1_02ba_odBoxOk 3
      ⟨833, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_130 :
    b6r1_02ba_odBoxOk 3
      ⟨835, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_131 :
    b6r1_02ba_odBoxOk 3
      ⟨837, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_132 :
    b6r1_02ba_odBoxOk 3
      ⟨839, 841, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_133 :
    b6r1_02ba_odBoxOk 3
      ⟨841, 843, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_134 :
    b6r1_02ba_odBoxOk 3
      ⟨843, 845, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_135 :
    b6r1_02ba_odBoxOk 3
      ⟨845, 847, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_136 :
    b6r1_02ba_odBoxOk 3
      ⟨847, 849, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_137 :
    b6r1_02ba_odBoxOk 3
      ⟨849, 851, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_138 :
    b6r1_02ba_odBoxOk 3
      ⟨851, 853, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_139 :
    b6r1_02ba_odBoxOk 3
      ⟨853, 855, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_140 :
    b6r1_02ba_odBoxOk 3
      ⟨855, 857, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_141 :
    b6r1_02ba_odBoxOk 3
      ⟨857, 859, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_142 :
    b6r1_02ba_odBoxOk 3
      ⟨859, 861, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_143 :
    b6r1_02ba_odBoxOk 3
      ⟨861, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_144 :
    b6r1_02ba_odBoxOk 3
      ⟨863, 865, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_145 :
    b6r1_02ba_odBoxOk 3
      ⟨865, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_146 :
    b6r1_02ba_odBoxOk 3
      ⟨867, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_147 :
    b6r1_02ba_odBoxOk 3
      ⟨869, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_148 :
    b6r1_02ba_odBoxOk 3
      ⟨871, 873, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_149 :
    b6r1_02ba_odBoxOk 3
      ⟨873, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_150 :
    b6r1_02ba_odBoxOk 3
      ⟨875, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_151 :
    b6r1_02ba_odBoxOk 3
      ⟨877, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_152 :
    b6r1_02ba_odBoxOk 3
      ⟨879, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_153 :
    b6r1_02ba_odBoxOk 3
      ⟨881, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_154 :
    b6r1_02ba_odBoxOk 3
      ⟨883, 885, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_155 :
    b6r1_02ba_odBoxOk 3
      ⟨885, 887, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_156 :
    b6r1_02ba_odBoxOk 3
      ⟨887, 889, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_157 :
    b6r1_02ba_odBoxOk 3
      ⟨889, 891, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_158 :
    b6r1_02ba_odBoxOk 3
      ⟨891, 892, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_159 :
    b6r1_02ba_odBoxOk 3
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_160 :
    b6r1_02ba_odBoxOk 3
      ⟨893, 894, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_161 :
    b6r1_02ba_odBoxOk 3
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_162 :
    b6r1_02ba_odBoxOk 3
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_163 :
    b6r1_02ba_odBoxOk 3
      ⟨896, 897, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_164 :
    b6r1_02ba_odBoxOk 3
      ⟨897, 898, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_165 :
    b6r1_02ba_odBoxOk 3
      ⟨898, 899, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_166 :
    b6r1_02ba_odBoxOk 3
      ⟨899, 900, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_167 :
    b6r1_02ba_odBoxOk 3
      ⟨900, 901, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_168 :
    b6r1_02ba_odBoxOk 3
      ⟨901, 902, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_169 :
    b6r1_02ba_odBoxOk 3
      ⟨902, 903, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_170 :
    b6r1_02ba_odBoxOk 3
      ⟨903, 904, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_171 :
    b6r1_02ba_odBoxOk 3
      ⟨904, 905, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_172 :
    b6r1_02ba_odBoxOk 3
      ⟨905, 906, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_173 :
    b6r1_02ba_odBoxOk 3
      ⟨906, 907, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_174 :
    b6r1_02ba_odBoxOk 3
      ⟨907, 908, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_175 :
    b6r1_02ba_odBoxOk 3
      ⟨908, 909, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_176 :
    b6r1_02ba_odBoxOk 3
      ⟨909, 910, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_177 :
    b6r1_02ba_odBoxOk 3
      ⟨910, 911, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_178 :
    b6r1_02ba_odBoxOk 3
      ⟨911, 912, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_179 :
    b6r1_02ba_odBoxOk 3
      ⟨912, 913, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_180 :
    b6r1_02ba_odBoxOk 3
      ⟨913, 914, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_181 :
    b6r1_02ba_odBoxOk 3
      ⟨914, 915, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_182 :
    b6r1_02ba_odBoxOk 3
      ⟨915, 916, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_183 :
    b6r1_02ba_odBoxOk 3
      ⟨916, 917, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_184 :
    b6r1_02ba_odBoxOk 3
      ⟨917, 918, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_185 :
    b6r1_02ba_odBoxOk 3
      ⟨918, 919, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_186 :
    b6r1_02ba_odBoxOk 3
      ⟨919, 920, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_187 :
    b6r1_02ba_odBoxOk 3
      ⟨920, 921, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_188 :
    b6r1_02ba_odBoxOk 3
      ⟨921, 922, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_189 :
    b6r1_02ba_odBoxOk 3
      ⟨922, 923, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_190 :
    b6r1_02ba_odBoxOk 3
      ⟨923, 924, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_191 :
    b6r1_02ba_odBoxOk 3
      ⟨924, 925, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_192 :
    b6r1_02ba_odBoxOk 3
      ⟨925, 926, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_193 :
    b6r1_02ba_odBoxOk 3
      ⟨926, 927, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_194 :
    b6r1_02ba_odBoxOk 3
      ⟨927, 928, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_195 :
    b6r1_02ba_odBoxOk 3
      ⟨928, 929, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_196 :
    b6r1_02ba_odBoxOk 3
      ⟨929, 930, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_197 :
    b6r1_02ba_odBoxOk 3
      ⟨930, 931, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_198 :
    b6r1_02ba_odBoxOk 3
      ⟨931, 932, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_199 :
    b6r1_02ba_odBoxOk 3
      ⟨466, 467, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_200 :
    b6r1_02ba_odBoxOk 3
      ⟨467, 468, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_201 :
    b6r1_02ba_odBoxOk 3
      ⟨468, 469, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_202 :
    b6r1_02ba_odBoxOk 3
      ⟨469, 470, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_203 :
    b6r1_02ba_odBoxOk 3
      ⟨470, 471, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_204 :
    b6r1_02ba_odBoxOk 3
      ⟨471, 472, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_205 :
    b6r1_02ba_odBoxOk 3
      ⟨472, 473, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_206 :
    b6r1_02ba_odBoxOk 3
      ⟨473, 474, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_207 :
    b6r1_02ba_odBoxOk 3
      ⟨474, 475, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_208 :
    b6r1_02ba_odBoxOk 3
      ⟨475, 476, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_209 :
    b6r1_02ba_odBoxOk 3
      ⟨476, 477, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_210 :
    b6r1_02ba_odBoxOk 3
      ⟨477, 478, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_211 :
    b6r1_02ba_odBoxOk 3
      ⟨478, 479, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_212 :
    b6r1_02ba_odBoxOk 3
      ⟨479, 480, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_213 :
    b6r1_02ba_odBoxOk 3
      ⟨480, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_214 :
    b6r1_02ba_odBoxOk 3
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_215 :
    b6r1_02ba_odBoxOk 3
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_216 :
    b6r1_02ba_odBoxOk 3
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_217 :
    b6r1_02ba_odBoxOk 3
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_218 :
    b6r1_02ba_odBoxOk 3
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_219 :
    b6r1_02ba_odBoxOk 3
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_220 :
    b6r1_02ba_odBoxOk 3
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_221 :
    b6r1_02ba_odBoxOk 3
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_222 :
    b6r1_02ba_odBoxOk 3
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_223 :
    b6r1_02ba_odBoxOk 3
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_224 :
    b6r1_02ba_odBoxOk 3
      ⟨491, 492, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_225 :
    b6r1_02ba_odBoxOk 3
      ⟨492, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_226 :
    b6r1_02ba_odBoxOk 3
      ⟨493, 495, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_227 :
    b6r1_02ba_odBoxOk 3
      ⟨495, 497, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_228 :
    b6r1_02ba_odBoxOk 3
      ⟨497, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_229 :
    b6r1_02ba_odBoxOk 3
      ⟨499, 501, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_230 :
    b6r1_02ba_odBoxOk 3
      ⟨501, 503, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_231 :
    b6r1_02ba_odBoxOk 3
      ⟨503, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_232 :
    b6r1_02ba_odBoxOk 3
      ⟨505, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_233 :
    b6r1_02ba_odBoxOk 3
      ⟨507, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_234 :
    b6r1_02ba_odBoxOk 3
      ⟨509, 511, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_235 :
    b6r1_02ba_odBoxOk 3
      ⟨511, 513, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_236 :
    b6r1_02ba_odBoxOk 3
      ⟨513, 515, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_237 :
    b6r1_02ba_odBoxOk 3
      ⟨515, 517, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_238 :
    b6r1_02ba_odBoxOk 3
      ⟨517, 519, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_239 :
    b6r1_02ba_odBoxOk 3
      ⟨519, 521, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_240 :
    b6r1_02ba_odBoxOk 3
      ⟨521, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_241 :
    b6r1_02ba_odBoxOk 3
      ⟨523, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_242 :
    b6r1_02ba_odBoxOk 3
      ⟨525, 527, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_243 :
    b6r1_02ba_odBoxOk 3
      ⟨527, 529, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_244 :
    b6r1_02ba_odBoxOk 3
      ⟨529, 531, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_245 :
    b6r1_02ba_odBoxOk 3
      ⟨531, 533, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_246 :
    b6r1_02ba_odBoxOk 3
      ⟨533, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_247 :
    b6r1_02ba_odBoxOk 3
      ⟨535, 537, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_248 :
    b6r1_02ba_odBoxOk 3
      ⟨537, 539, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_249 :
    b6r1_02ba_odBoxOk 3
      ⟨539, 541, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_250 :
    b6r1_02ba_odBoxOk 3
      ⟨541, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_251 :
    b6r1_02ba_odBoxOk 3
      ⟨543, 545, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_252 :
    b6r1_02ba_odBoxOk 3
      ⟨545, 547, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_253 :
    b6r1_02ba_odBoxOk 3
      ⟨547, 549, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_254 :
    b6r1_02ba_odBoxOk 3
      ⟨549, 553, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_255 :
    b6r1_02ba_odBoxOk 3
      ⟨553, 557, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_256 :
    b6r1_02ba_odBoxOk 3
      ⟨557, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_257 :
    b6r1_02ba_odBoxOk 3
      ⟨561, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_258 :
    b6r1_02ba_odBoxOk 3
      ⟨565, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_259 :
    b6r1_02ba_odBoxOk 3
      ⟨569, 573, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_260 :
    b6r1_02ba_odBoxOk 3
      ⟨573, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_261 :
    b6r1_02ba_odBoxOk 3
      ⟨577, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_262 :
    b6r1_02ba_odBoxOk 3
      ⟨581, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_263 :
    b6r1_02ba_odBoxOk 3
      ⟨585, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_264 :
    b6r1_02ba_odBoxOk 3
      ⟨589, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_265 :
    b6r1_02ba_odBoxOk 3
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_266 :
    b6r1_02ba_odBoxOk 3
      ⟨597, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_267 :
    b6r1_02ba_odBoxOk 3
      ⟨601, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_268 :
    b6r1_02ba_odBoxOk 3
      ⟨605, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_269 :
    b6r1_02ba_odBoxOk 3
      ⟨609, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_270 :
    b6r1_02ba_odBoxOk 3
      ⟨613, 617, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_271 :
    b6r1_02ba_odBoxOk 3
      ⟨617, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_272 :
    b6r1_02ba_odBoxOk 3
      ⟨621, 625, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_273 :
    b6r1_02ba_odBoxOk 3
      ⟨625, 629, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_274 :
    b6r1_02ba_odBoxOk 3
      ⟨629, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_275 :
    b6r1_02ba_odBoxOk 3
      ⟨633, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_276 :
    b6r1_02ba_odBoxOk 3
      ⟨637, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_277 :
    b6r1_02ba_odBoxOk 3
      ⟨641, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_278 :
    b6r1_02ba_odBoxOk 3
      ⟨649, 657, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_279 :
    b6r1_02ba_odBoxOk 3
      ⟨657, 665, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_280 :
    b6r1_02ba_odBoxOk 3
      ⟨665, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_281 :
    b6r1_02ba_odBoxOk 3
      ⟨673, 681, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_282 :
    b6r1_02ba_odBoxOk 3
      ⟨681, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_283 :
    b6r1_02ba_odBoxOk 3
      ⟨689, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_284 :
    b6r1_02ba_odBoxOk 3
      ⟨697, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_285 :
    b6r1_02ba_odBoxOk 3
      ⟨705, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_286 :
    b6r1_02ba_odBoxOk 3
      ⟨713, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_287 :
    b6r1_02ba_odBoxOk 3
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_288 :
    b6r1_02ba_odBoxOk 3
      ⟨729, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_289 :
    b6r1_02ba_odBoxOk 3
      ⟨737, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_290 :
    b6r1_02ba_odBoxOk 3
      ⟨745, 753, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_291 :
    b6r1_02ba_odBoxOk 3
      ⟨753, 761, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_292 :
    b6r1_02ba_odBoxOk 3
      ⟨761, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_293 :
    b6r1_02ba_odBoxOk 3
      ⟨769, 777, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_294 :
    b6r1_02ba_odBoxOk 3
      ⟨777, 785, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_295 :
    b6r1_02ba_odBoxOk 3
      ⟨785, 793, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_296 :
    b6r1_02ba_odBoxOk 3
      ⟨793, 809, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_297 :
    b6r1_02ba_odBoxOk 3
      ⟨809, 825, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_298 :
    b6r1_02ba_odBoxOk 3
      ⟨825, 841, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_299 :
    b6r1_02ba_odBoxOk 3
      ⟨841, 857, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_300 :
    b6r1_02ba_odBoxOk 3
      ⟨857, 873, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_301 :
    b6r1_02ba_odBoxOk 3
      ⟨873, 889, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_302 :
    b6r1_02ba_odBoxOk 3
      ⟨889, 905, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_303 :
    b6r1_02ba_odBoxOk 3
      ⟨905, 921, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_304 :
    b6r1_02ba_odBoxOk 3
      ⟨921, 937, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_305 :
    b6r1_02ba_odBoxOk 3
      ⟨937, 953, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_306 :
    b6r1_02ba_odBoxOk 3
      ⟨953, 969, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_307 :
    b6r1_02ba_odBoxOk 3
      ⟨969, 985, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_308 :
    b6r1_02ba_odBoxOk 3
      ⟨985, 1001, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_309 :
    b6r1_02ba_odBoxOk 3
      ⟨1001, 1017, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_310 :
    b6r1_02ba_odBoxOk 3
      ⟨1017, 1033, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_311 :
    b6r1_02ba_odBoxOk 3
      ⟨1033, 1049, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_312 :
    b6r1_02ba_odBoxOk 3
      ⟨1049, 1065, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_313 :
    b6r1_02ba_odBoxOk 3
      ⟨1065, 1097, 64, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_314 :
    b6r1_02ba_odBoxOk 3
      ⟨1097, 1129, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_315 :
    b6r1_02ba_odBoxOk 3
      ⟨1129, 1161, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_316 :
    b6r1_02ba_odBoxOk 3
      ⟨1161, 1193, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_317 :
    b6r1_02ba_odBoxOk 3
      ⟨1193, 1225, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_318 :
    b6r1_02ba_odBoxOk 3
      ⟨1225, 1257, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_319 :
    b6r1_02ba_odBoxOk 3
      ⟨1257, 1289, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_320 :
    b6r1_02ba_odBoxOk 3
      ⟨1289, 1321, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_321 :
    b6r1_02ba_odBoxOk 3
      ⟨1321, 1353, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_322 :
    b6r1_02ba_odBoxOk 3
      ⟨1353, 1385, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_323 :
    b6r1_02ba_odBoxOk 3
      ⟨1385, 1417, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_324 :
    b6r1_02ba_odBoxOk 3
      ⟨1417, 1449, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_325 :
    b6r1_02ba_odBoxOk 3
      ⟨1449, 1481, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_326 :
    b6r1_02ba_odBoxOk 3
      ⟨1481, 1513, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_327 :
    b6r1_02ba_odBoxOk 3
      ⟨1513, 1545, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_328 :
    b6r1_02ba_odBoxOk 3
      ⟨1545, 1577, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_329 :
    b6r1_02ba_odBoxOk 3
      ⟨1577, 1609, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_330 :
    b6r1_02ba_odBoxOk 3
      ⟨1609, 1641, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_331 :
    b6r1_02ba_odBoxOk 3
      ⟨1641, 1705, 64, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_332 :
    b6r1_02ba_odBoxOk 3
      ⟨1705, 1769, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_333 :
    b6r1_02ba_odBoxOk 3
      ⟨1769, 1833, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_334 :
    b6r1_02ba_odBoxOk 3
      ⟨1833, 1897, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_335 :
    b6r1_02ba_odBoxOk 3
      ⟨1897, 1961, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_336 :
    b6r1_02ba_odBoxOk 3
      ⟨1961, 2025, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_337 :
    b6r1_02ba_odBoxOk 3
      ⟨2025, 2089, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_338 :
    b6r1_02ba_odBoxOk 3
      ⟨2089, 2153, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_339 :
    b6r1_02ba_odBoxOk 3
      ⟨2153, 2217, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_340 :
    b6r1_02ba_odBoxOk 3
      ⟨2217, 2281, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_341 :
    b6r1_02ba_odBoxOk 3
      ⟨2281, 2345, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_342 :
    b6r1_02ba_odBoxOk 3
      ⟨2345, 2409, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_343 :
    b6r1_02ba_odBoxOk 3
      ⟨2409, 2473, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_344 :
    b6r1_02ba_odBoxOk 3
      ⟨2473, 2537, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_345 :
    b6r1_02ba_odBoxOk 3
      ⟨2537, 2601, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_346 :
    b6r1_02ba_odBoxOk 3
      ⟨2601, 2665, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_347 :
    b6r1_02ba_odBoxOk 3
      ⟨2665, 2729, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_348 :
    b6r1_02ba_odBoxOk 3
      ⟨2729, 2793, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_349 :
    b6r1_02ba_odBoxOk 3
      ⟨2793, 2857, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_350 :
    b6r1_02ba_odBoxOk 3
      ⟨2857, 2985, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_351 :
    b6r1_02ba_odBoxOk 3
      ⟨2985, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 3
      48 1
      606 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 3
      48 1
      4 1 (b6r1_02ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_59 <|
  hr
private theorem b6r1_02ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 3
      48 1
      801 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 3
      48 1
      606 128 (b6r1_02ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_119 <|
  hr
private theorem b6r1_02ba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 3
      48 1
      913 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 3
      48 1
      801 128 (b6r1_02ba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_179 <|
  hr
private theorem b6r1_02ba_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 3
      48 1
      521 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 3
      48 1
      913 128 (b6r1_02ba_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_239 <|
  hr
private theorem b6r1_02ba_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 3
      48 1
      857 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 3
      48 1
      521 64 (b6r1_02ba_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_299 <|
  hr
private theorem b6r1_02ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 3
      48 1
      857 64 b6r1_02ba_od3_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od3_351 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_02ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 3
      48 1
      4 1 b6r1_02ba_od3_boxes = true :=
  b6r1_02ba_od3_ok_s0 <|
  b6r1_02ba_od3_ok_s1 <|
  b6r1_02ba_od3_ok_s2 <|
  b6r1_02ba_od3_ok_s3 <|
  b6r1_02ba_od3_ok_s4 <|
  b6r1_02ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
