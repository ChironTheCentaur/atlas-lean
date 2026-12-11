/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.518225,0.5184]x[1.396,1.39625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6q1_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bba_od3_0 :
    b6q1_03bba_odBoxOk 3
      ⟨128, 129, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_1 :
    b6q1_03bba_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_2 :
    b6q1_03bba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_3 :
    b6q1_03bba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_4 :
    b6q1_03bba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_5 :
    b6q1_03bba_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_6 :
    b6q1_03bba_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_7 :
    b6q1_03bba_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_8 :
    b6q1_03bba_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_9 :
    b6q1_03bba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_10 :
    b6q1_03bba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_11 :
    b6q1_03bba_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_12 :
    b6q1_03bba_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_13 :
    b6q1_03bba_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_14 :
    b6q1_03bba_odBoxOk 3
      ⟨284, 285, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_15 :
    b6q1_03bba_odBoxOk 3
      ⟨285, 286, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_16 :
    b6q1_03bba_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_17 :
    b6q1_03bba_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_18 :
    b6q1_03bba_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_19 :
    b6q1_03bba_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_20 :
    b6q1_03bba_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_21 :
    b6q1_03bba_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_22 :
    b6q1_03bba_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_23 :
    b6q1_03bba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_24 :
    b6q1_03bba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_25 :
    b6q1_03bba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_26 :
    b6q1_03bba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_27 :
    b6q1_03bba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_28 :
    b6q1_03bba_odBoxOk 3
      ⟨586, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_29 :
    b6q1_03bba_odBoxOk 3
      ⟨587, 588, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_30 :
    b6q1_03bba_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_31 :
    b6q1_03bba_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_32 :
    b6q1_03bba_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_33 :
    b6q1_03bba_odBoxOk 3
      ⟨1179, 1180, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_34 :
    b6q1_03bba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_35 :
    b6q1_03bba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_36 :
    b6q1_03bba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_37 :
    b6q1_03bba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_38 :
    b6q1_03bba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_39 :
    b6q1_03bba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_40 :
    b6q1_03bba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_41 :
    b6q1_03bba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_42 :
    b6q1_03bba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_43 :
    b6q1_03bba_odBoxOk 3
      ⟨1189, 1190, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_44 :
    b6q1_03bba_odBoxOk 3
      ⟨1190, 1191, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_45 :
    b6q1_03bba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_46 :
    b6q1_03bba_odBoxOk 3
      ⟨1192, 1193, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_47 :
    b6q1_03bba_odBoxOk 3
      ⟨1193, 1194, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_48 :
    b6q1_03bba_odBoxOk 3
      ⟨1194, 1195, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_49 :
    b6q1_03bba_odBoxOk 3
      ⟨1195, 1196, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_50 :
    b6q1_03bba_odBoxOk 3
      ⟨1196, 1197, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_51 :
    b6q1_03bba_odBoxOk 3
      ⟨1197, 1198, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_52 :
    b6q1_03bba_odBoxOk 3
      ⟨599, 600, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_53 :
    b6q1_03bba_odBoxOk 3
      ⟨600, 601, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_54 :
    b6q1_03bba_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_55 :
    b6q1_03bba_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_56 :
    b6q1_03bba_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_57 :
    b6q1_03bba_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_58 :
    b6q1_03bba_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_59 :
    b6q1_03bba_odBoxOk 3
      ⟨606, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_60 :
    b6q1_03bba_odBoxOk 3
      ⟨607, 608, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_61 :
    b6q1_03bba_odBoxOk 3
      ⟨304, 305, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_62 :
    b6q1_03bba_odBoxOk 3
      ⟨305, 306, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_63 :
    b6q1_03bba_odBoxOk 3
      ⟨306, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_64 :
    b6q1_03bba_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_65 :
    b6q1_03bba_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_66 :
    b6q1_03bba_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_67 :
    b6q1_03bba_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_68 :
    b6q1_03bba_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_69 :
    b6q1_03bba_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_70 :
    b6q1_03bba_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_71 :
    b6q1_03bba_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_72 :
    b6q1_03bba_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_73 :
    b6q1_03bba_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_74 :
    b6q1_03bba_odBoxOk 3
      ⟨317, 319, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_75 :
    b6q1_03bba_odBoxOk 3
      ⟨319, 321, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_76 :
    b6q1_03bba_odBoxOk 3
      ⟨321, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_77 :
    b6q1_03bba_odBoxOk 3
      ⟨323, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_78 :
    b6q1_03bba_odBoxOk 3
      ⟨325, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_79 :
    b6q1_03bba_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_80 :
    b6q1_03bba_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_81 :
    b6q1_03bba_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_82 :
    b6q1_03bba_odBoxOk 3
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_83 :
    b6q1_03bba_odBoxOk 3
      ⟨335, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_84 :
    b6q1_03bba_odBoxOk 3
      ⟨337, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_85 :
    b6q1_03bba_odBoxOk 3
      ⟨339, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_86 :
    b6q1_03bba_odBoxOk 3
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_87 :
    b6q1_03bba_odBoxOk 3
      ⟨343, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_88 :
    b6q1_03bba_odBoxOk 3
      ⟨345, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_89 :
    b6q1_03bba_odBoxOk 3
      ⟨347, 349, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_90 :
    b6q1_03bba_odBoxOk 3
      ⟨349, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_91 :
    b6q1_03bba_odBoxOk 3
      ⟨351, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_92 :
    b6q1_03bba_odBoxOk 3
      ⟨353, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_93 :
    b6q1_03bba_odBoxOk 3
      ⟨355, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_94 :
    b6q1_03bba_odBoxOk 3
      ⟨357, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_95 :
    b6q1_03bba_odBoxOk 3
      ⟨359, 361, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_96 :
    b6q1_03bba_odBoxOk 3
      ⟨361, 363, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_97 :
    b6q1_03bba_odBoxOk 3
      ⟨363, 365, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_98 :
    b6q1_03bba_odBoxOk 3
      ⟨365, 367, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_99 :
    b6q1_03bba_odBoxOk 3
      ⟨367, 369, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_100 :
    b6q1_03bba_odBoxOk 3
      ⟨369, 371, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_101 :
    b6q1_03bba_odBoxOk 3
      ⟨371, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_102 :
    b6q1_03bba_odBoxOk 3
      ⟨373, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_103 :
    b6q1_03bba_odBoxOk 3
      ⟨375, 377, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_104 :
    b6q1_03bba_odBoxOk 3
      ⟨377, 379, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_105 :
    b6q1_03bba_odBoxOk 3
      ⟨379, 381, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_106 :
    b6q1_03bba_odBoxOk 3
      ⟨381, 382, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_107 :
    b6q1_03bba_odBoxOk 3
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_108 :
    b6q1_03bba_odBoxOk 3
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_109 :
    b6q1_03bba_odBoxOk 3
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_110 :
    b6q1_03bba_odBoxOk 3
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_111 :
    b6q1_03bba_odBoxOk 3
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_112 :
    b6q1_03bba_odBoxOk 3
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_113 :
    b6q1_03bba_odBoxOk 3
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_114 :
    b6q1_03bba_odBoxOk 3
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_115 :
    b6q1_03bba_odBoxOk 3
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_116 :
    b6q1_03bba_odBoxOk 3
      ⟨391, 392, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_117 :
    b6q1_03bba_odBoxOk 3
      ⟨392, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_118 :
    b6q1_03bba_odBoxOk 3
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_119 :
    b6q1_03bba_odBoxOk 3
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_120 :
    b6q1_03bba_odBoxOk 3
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_121 :
    b6q1_03bba_odBoxOk 3
      ⟨396, 397, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_122 :
    b6q1_03bba_odBoxOk 3
      ⟨397, 398, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_123 :
    b6q1_03bba_odBoxOk 3
      ⟨398, 399, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_124 :
    b6q1_03bba_odBoxOk 3
      ⟨399, 400, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_125 :
    b6q1_03bba_odBoxOk 3
      ⟨400, 401, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_126 :
    b6q1_03bba_odBoxOk 3
      ⟨401, 402, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_127 :
    b6q1_03bba_odBoxOk 3
      ⟨402, 403, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_128 :
    b6q1_03bba_odBoxOk 3
      ⟨403, 404, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_129 :
    b6q1_03bba_odBoxOk 3
      ⟨404, 405, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_130 :
    b6q1_03bba_odBoxOk 3
      ⟨405, 406, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_131 :
    b6q1_03bba_odBoxOk 3
      ⟨406, 407, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_132 :
    b6q1_03bba_odBoxOk 3
      ⟨407, 408, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_133 :
    b6q1_03bba_odBoxOk 3
      ⟨408, 409, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_134 :
    b6q1_03bba_odBoxOk 3
      ⟨409, 410, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_135 :
    b6q1_03bba_odBoxOk 3
      ⟨410, 411, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_136 :
    b6q1_03bba_odBoxOk 3
      ⟨411, 412, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_137 :
    b6q1_03bba_odBoxOk 3
      ⟨412, 413, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_138 :
    b6q1_03bba_odBoxOk 3
      ⟨413, 415, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_139 :
    b6q1_03bba_odBoxOk 3
      ⟨415, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_140 :
    b6q1_03bba_odBoxOk 3
      ⟨417, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_141 :
    b6q1_03bba_odBoxOk 3
      ⟨419, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_142 :
    b6q1_03bba_odBoxOk 3
      ⟨421, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_143 :
    b6q1_03bba_odBoxOk 3
      ⟨423, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_144 :
    b6q1_03bba_odBoxOk 3
      ⟨425, 427, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_145 :
    b6q1_03bba_odBoxOk 3
      ⟨427, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_146 :
    b6q1_03bba_odBoxOk 3
      ⟨429, 431, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_147 :
    b6q1_03bba_odBoxOk 3
      ⟨431, 433, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_148 :
    b6q1_03bba_odBoxOk 3
      ⟨433, 435, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_149 :
    b6q1_03bba_odBoxOk 3
      ⟨435, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_150 :
    b6q1_03bba_odBoxOk 3
      ⟨437, 439, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_151 :
    b6q1_03bba_odBoxOk 3
      ⟨439, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_152 :
    b6q1_03bba_odBoxOk 3
      ⟨443, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_153 :
    b6q1_03bba_odBoxOk 3
      ⟨447, 451, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_154 :
    b6q1_03bba_odBoxOk 3
      ⟨451, 455, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_155 :
    b6q1_03bba_odBoxOk 3
      ⟨455, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_156 :
    b6q1_03bba_odBoxOk 3
      ⟨459, 463, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_157 :
    b6q1_03bba_odBoxOk 3
      ⟨463, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_158 :
    b6q1_03bba_odBoxOk 3
      ⟨467, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_159 :
    b6q1_03bba_odBoxOk 3
      ⟨471, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_160 :
    b6q1_03bba_odBoxOk 3
      ⟨475, 479, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_161 :
    b6q1_03bba_odBoxOk 3
      ⟨479, 483, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_162 :
    b6q1_03bba_odBoxOk 3
      ⟨483, 487, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_163 :
    b6q1_03bba_odBoxOk 3
      ⟨487, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_164 :
    b6q1_03bba_odBoxOk 3
      ⟨491, 495, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_165 :
    b6q1_03bba_odBoxOk 3
      ⟨495, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_166 :
    b6q1_03bba_odBoxOk 3
      ⟨503, 511, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_167 :
    b6q1_03bba_odBoxOk 3
      ⟨511, 519, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_168 :
    b6q1_03bba_odBoxOk 3
      ⟨519, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_169 :
    b6q1_03bba_odBoxOk 3
      ⟨527, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_170 :
    b6q1_03bba_odBoxOk 3
      ⟨535, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_171 :
    b6q1_03bba_odBoxOk 3
      ⟨543, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_172 :
    b6q1_03bba_odBoxOk 3
      ⟨551, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_173 :
    b6q1_03bba_odBoxOk 3
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_174 :
    b6q1_03bba_odBoxOk 3
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_175 :
    b6q1_03bba_odBoxOk 3
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_176 :
    b6q1_03bba_odBoxOk 3
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_177 :
    b6q1_03bba_odBoxOk 3
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_178 :
    b6q1_03bba_odBoxOk 3
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_179 :
    b6q1_03bba_odBoxOk 3
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_180 :
    b6q1_03bba_odBoxOk 3
      ⟨615, 623, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_181 :
    b6q1_03bba_odBoxOk 3
      ⟨623, 639, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_182 :
    b6q1_03bba_odBoxOk 3
      ⟨639, 655, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_183 :
    b6q1_03bba_odBoxOk 3
      ⟨655, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_184 :
    b6q1_03bba_odBoxOk 3
      ⟨671, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_185 :
    b6q1_03bba_odBoxOk 3
      ⟨687, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_186 :
    b6q1_03bba_odBoxOk 3
      ⟨703, 719, 64, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_187 :
    b6q1_03bba_odBoxOk 3
      ⟨719, 735, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_188 :
    b6q1_03bba_odBoxOk 3
      ⟨735, 751, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_189 :
    b6q1_03bba_odBoxOk 3
      ⟨751, 767, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_190 :
    b6q1_03bba_odBoxOk 3
      ⟨767, 783, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_191 :
    b6q1_03bba_odBoxOk 3
      ⟨783, 799, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_192 :
    b6q1_03bba_odBoxOk 3
      ⟨799, 815, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_193 :
    b6q1_03bba_odBoxOk 3
      ⟨815, 831, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_194 :
    b6q1_03bba_odBoxOk 3
      ⟨831, 847, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_195 :
    b6q1_03bba_odBoxOk 3
      ⟨847, 863, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_196 :
    b6q1_03bba_odBoxOk 3
      ⟨863, 879, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_197 :
    b6q1_03bba_odBoxOk 3
      ⟨879, 895, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_198 :
    b6q1_03bba_odBoxOk 3
      ⟨895, 927, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_199 :
    b6q1_03bba_odBoxOk 3
      ⟨927, 959, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_200 :
    b6q1_03bba_odBoxOk 3
      ⟨959, 991, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_201 :
    b6q1_03bba_odBoxOk 3
      ⟨991, 1023, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_202 :
    b6q1_03bba_odBoxOk 3
      ⟨1023, 1055, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_203 :
    b6q1_03bba_odBoxOk 3
      ⟨1055, 1087, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_204 :
    b6q1_03bba_odBoxOk 3
      ⟨1087, 1119, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_205 :
    b6q1_03bba_odBoxOk 3
      ⟨1119, 1151, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_206 :
    b6q1_03bba_odBoxOk 3
      ⟨1151, 1183, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_207 :
    b6q1_03bba_odBoxOk 3
      ⟨1183, 1215, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_208 :
    b6q1_03bba_odBoxOk 3
      ⟨1215, 1247, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_209 :
    b6q1_03bba_odBoxOk 3
      ⟨1247, 1279, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_210 :
    b6q1_03bba_odBoxOk 3
      ⟨1279, 1311, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_211 :
    b6q1_03bba_odBoxOk 3
      ⟨1311, 1343, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_212 :
    b6q1_03bba_odBoxOk 3
      ⟨1343, 1375, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_213 :
    b6q1_03bba_odBoxOk 3
      ⟨1375, 1439, 64, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_214 :
    b6q1_03bba_odBoxOk 3
      ⟨1439, 1503, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_215 :
    b6q1_03bba_odBoxOk 3
      ⟨1503, 1567, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_216 :
    b6q1_03bba_odBoxOk 3
      ⟨1567, 1631, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_217 :
    b6q1_03bba_odBoxOk 3
      ⟨1631, 1695, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_218 :
    b6q1_03bba_odBoxOk 3
      ⟨1695, 1759, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_219 :
    b6q1_03bba_odBoxOk 3
      ⟨1759, 1823, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_220 :
    b6q1_03bba_odBoxOk 3
      ⟨1823, 1887, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_221 :
    b6q1_03bba_odBoxOk 3
      ⟨1887, 1951, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_222 :
    b6q1_03bba_odBoxOk 3
      ⟨1951, 2015, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_223 :
    b6q1_03bba_odBoxOk 3
      ⟨2015, 2079, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_224 :
    b6q1_03bba_odBoxOk 3
      ⟨2079, 2143, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_225 :
    b6q1_03bba_odBoxOk 3
      ⟨2143, 2207, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_226 :
    b6q1_03bba_odBoxOk 3
      ⟨2207, 2271, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_227 :
    b6q1_03bba_odBoxOk 3
      ⟨2271, 2335, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_228 :
    b6q1_03bba_odBoxOk 3
      ⟨2335, 2399, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_229 :
    b6q1_03bba_odBoxOk 3
      ⟨2399, 2527, 64, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_230 :
    b6q1_03bba_odBoxOk 3
      ⟨2527, 2655, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_231 :
    b6q1_03bba_odBoxOk 3
      ⟨2655, 2783, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_232 :
    b6q1_03bba_odBoxOk 3
      ⟨2783, 2911, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_233 :
    b6q1_03bba_odBoxOk 3
      ⟨5822, 5983, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_234 :
    b6q1_03bba_odBoxOk 3
      ⟨5983, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 3
      48 1
      607 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 3
      48 1
      4 1 (b6q1_03bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_59 <|
  hr
private theorem b6q1_03bba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 3
      48 1
      395 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 3
      48 1
      607 128 (b6q1_03bba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_119 <|
  hr
private theorem b6q1_03bba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 3
      48 1
      615 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 3
      48 1
      395 64 (b6q1_03bba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_179 <|
  hr
private theorem b6q1_03bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 3
      48 1
      615 64 b6q1_03bba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od3_234 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 3
      48 1
      4 1 b6q1_03bba_od3_boxes = true :=
  b6q1_03bba_od3_ok_s0 <|
  b6q1_03bba_od3_ok_s1 <|
  b6q1_03bba_od3_ok_s2 <|
  b6q1_03bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
