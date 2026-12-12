/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01bbbbaCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.39625,1.396375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t06u_01bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01bbbba_od3_0 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_1 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_2 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_3 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_4 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_5 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨265, 267, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_6 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_7 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_8 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_9 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_10 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_11 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_12 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_13 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨281, 283, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_14 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_15 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_16 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_17 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_18 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_19 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_20 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_21 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_22 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_23 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_24 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_25 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_26 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_27 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_28 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_29 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_30 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_31 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_32 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_33 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_34 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_35 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_36 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_37 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_38 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_39 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_40 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_41 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_42 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_43 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_44 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_45 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1189, 1190, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_46 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1190, 1191, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_47 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_48 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1192, 1193, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_49 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_50 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1194, 1195, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_51 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1195, 1196, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_52 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1196, 1197, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_53 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1197, 1198, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_54 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1198, 1199, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_55 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1199, 1200, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_56 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1200, 1201, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_57 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1201, 1202, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_58 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨601, 602, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_59 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨602, 603, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_60 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨603, 604, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_61 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨604, 605, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_62 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_63 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨606, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_64 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨607, 608, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_65 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨608, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_66 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨609, 610, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_67 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨610, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_68 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨611, 612, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_69 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨612, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_70 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨613, 615, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_71 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_72 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_73 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨619, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_74 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_75 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_76 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_77 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_78 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_79 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_80 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_81 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_82 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_83 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_84 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_85 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_86 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨645, 649, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_87 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨649, 653, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_88 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨653, 657, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_89 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨657, 661, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_90 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨661, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_91 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨665, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_92 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨669, 673, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_93 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨673, 677, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_94 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨677, 681, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_95 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨681, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_96 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨685, 689, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_97 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨689, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_98 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨693, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_99 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨697, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_100 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨701, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_101 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨705, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_102 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨709, 713, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_103 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨713, 717, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_104 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨717, 721, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_105 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨721, 725, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_106 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨725, 729, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_107 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨729, 733, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_108 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨733, 737, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_109 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨737, 741, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_110 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨741, 745, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_111 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨745, 749, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_112 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨749, 753, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_113 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨753, 757, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_114 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨757, 761, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_115 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨761, 765, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_116 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨765, 769, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_117 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨769, 773, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_118 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨773, 777, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_119 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨777, 781, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_120 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨781, 785, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_121 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨785, 789, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_122 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨789, 793, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_123 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨793, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_124 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨797, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_125 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨801, 805, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_126 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨805, 809, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_127 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨809, 813, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_128 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨813, 817, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_129 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨817, 821, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_130 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨821, 825, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_131 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨825, 829, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_132 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨829, 833, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_133 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨833, 837, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_134 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨837, 841, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_135 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨841, 845, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_136 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨845, 849, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_137 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨849, 853, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_138 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨853, 857, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_139 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨857, 861, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_140 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨861, 865, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_141 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨865, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_142 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨869, 873, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_143 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨873, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_144 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨877, 881, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_145 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨881, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_146 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨885, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_147 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨889, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_148 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨893, 897, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_149 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨897, 901, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_150 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨901, 905, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_151 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨905, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_152 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨909, 913, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_153 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨913, 917, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_154 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨917, 921, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_155 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨921, 925, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_156 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨925, 929, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_157 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨929, 933, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_158 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨933, 937, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_159 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨937, 941, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_160 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨941, 945, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_161 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨945, 949, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_162 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨949, 953, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_163 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨953, 957, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_164 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨957, 961, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_165 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨961, 965, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_166 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨965, 969, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_167 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨969, 973, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_168 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨973, 977, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_169 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨977, 981, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_170 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨981, 985, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_171 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨985, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_172 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨989, 993, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_173 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨993, 997, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_174 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨997, 1001, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_175 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1001, 1005, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_176 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1005, 1009, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_177 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1009, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_178 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1013, 1017, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_179 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1017, 1021, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_180 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1021, 1025, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_181 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1025, 1029, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_182 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1029, 1033, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_183 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1033, 1037, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_184 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1037, 1041, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_185 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1041, 1045, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_186 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1045, 1049, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_187 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1049, 1053, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_188 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1053, 1057, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_189 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1057, 1061, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_190 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1061, 1065, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_191 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1065, 1069, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_192 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1069, 1073, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_193 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1073, 1077, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_194 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1077, 1081, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_195 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1081, 1085, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_196 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1085, 1089, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_197 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1089, 1093, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_198 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1093, 1097, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_199 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1097, 1101, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_200 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1101, 1105, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_201 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1105, 1109, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_202 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1109, 1113, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_203 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1113, 1117, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_204 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1117, 1121, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_205 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1121, 1125, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_206 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1125, 1129, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_207 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1129, 1133, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_208 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1133, 1137, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_209 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1137, 1141, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_210 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1141, 1145, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_211 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1145, 1149, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_212 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1149, 1153, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_213 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1153, 1157, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_214 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1157, 1161, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_215 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1161, 1165, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_216 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1165, 1169, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_217 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1169, 1177, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_218 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1177, 1185, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_219 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1185, 1193, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_220 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1193, 1201, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_221 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1201, 1209, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_222 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1209, 1217, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_223 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1217, 1225, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_224 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1225, 1233, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_225 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1233, 1241, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_226 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1241, 1249, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_227 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1249, 1257, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_228 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1257, 1265, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_229 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1265, 1273, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_230 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1273, 1281, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_231 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1281, 1289, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_232 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1289, 1297, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_233 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1297, 1305, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_234 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1305, 1313, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_235 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1313, 1321, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_236 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1321, 1337, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_237 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1337, 1353, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_238 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1353, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_239 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1369, 1385, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_240 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1385, 1401, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_241 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1401, 1417, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_242 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1417, 1433, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_243 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1433, 1449, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_244 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1449, 1465, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_245 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1465, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_246 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1481, 1497, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_247 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1497, 1513, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_248 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1513, 1529, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_249 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1529, 1545, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_250 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1545, 1561, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_251 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1561, 1577, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_252 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1577, 1609, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_253 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1609, 1641, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_254 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1641, 1673, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_255 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1673, 1705, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_256 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1705, 1737, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_257 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1737, 1769, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_258 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1769, 1801, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_259 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1801, 1833, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_260 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1833, 1865, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_261 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1865, 1897, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_262 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1897, 1929, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_263 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1929, 1961, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_264 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1961, 1993, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_265 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨1993, 2025, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_266 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2025, 2089, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_267 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2089, 2153, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_268 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2153, 2217, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_269 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2217, 2281, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_270 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2281, 2345, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_271 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2345, 2409, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_272 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2409, 2473, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_273 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2473, 2537, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_274 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2537, 2601, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_275 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2601, 2665, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_276 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2665, 2729, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_277 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2729, 2793, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_278 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2793, 2857, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_279 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2857, 2921, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_280 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨2921, 3049, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_281 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨3049, 3177, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_282 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨3177, 3305, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_283 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨3305, 3433, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_284 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨3433, 3561, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_285 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨3561, 3689, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_286 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨3689, 3817, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_287 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨3817, 3945, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_288 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨3945, 4073, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_289 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨4073, 4201, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_290 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨4201, 4329, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_291 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨4329, 4457, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_292 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨4457, 4585, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_293 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨4585, 4841, 128, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_294 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨4841, 5097, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_295 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨5097, 5353, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_296 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨5353, 5609, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_297 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨5609, 5865, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_298 :
    m9t06u_01bbbba_odBoxOk 3
      ⟨5865, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 3
      48 1
      603 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 3
      48 1
      4 1 (m9t06u_01bbbba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_59 <|
  hr
private theorem m9t06u_01bbbba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 3
      48 1
      781 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 3
      48 1
      603 128 (m9t06u_01bbbba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_119 <|
  hr
private theorem m9t06u_01bbbba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 3
      48 1
      1021 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 3
      48 1
      781 128 (m9t06u_01bbbba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_179 <|
  hr
private theorem m9t06u_01bbbba_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 3
      48 1
      1385 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 3
      48 1
      1021 128 (m9t06u_01bbbba_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_239 <|
  hr
private theorem m9t06u_01bbbba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 3
      48 1
      1385 128 m9t06u_01bbbba_od3_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od3_298 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06u_01bbbba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 3
      48 1
      4 1 m9t06u_01bbbba_od3_boxes = true :=
  m9t06u_01bbbba_od3_ok_s0 <|
  m9t06u_01bbbba_od3_ok_s1 <|
  m9t06u_01bbbba_od3_ok_s2 <|
  m9t06u_01bbbba_od3_ok_s3 <|
  m9t06u_01bbbba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
