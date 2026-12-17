/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.518225,0.5184]x[1.3955,1.39575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6s2t7_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2t7_00bba_od3_0 :
    b6s2t7_00bba_odBoxOk 3
      ⟨256, 257, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_1 :
    b6s2t7_00bba_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_2 :
    b6s2t7_00bba_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_3 :
    b6s2t7_00bba_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_4 :
    b6s2t7_00bba_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_5 :
    b6s2t7_00bba_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_6 :
    b6s2t7_00bba_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_7 :
    b6s2t7_00bba_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_8 :
    b6s2t7_00bba_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_9 :
    b6s2t7_00bba_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_10 :
    b6s2t7_00bba_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_11 :
    b6s2t7_00bba_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_12 :
    b6s2t7_00bba_odBoxOk 3
      ⟨279, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_13 :
    b6s2t7_00bba_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_14 :
    b6s2t7_00bba_odBoxOk 3
      ⟨283, 285, 64, 44, 20, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_15 :
    b6s2t7_00bba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_16 :
    b6s2t7_00bba_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_17 :
    b6s2t7_00bba_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_18 :
    b6s2t7_00bba_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_19 :
    b6s2t7_00bba_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_20 :
    b6s2t7_00bba_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_21 :
    b6s2t7_00bba_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_22 :
    b6s2t7_00bba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_23 :
    b6s2t7_00bba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_24 :
    b6s2t7_00bba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_25 :
    b6s2t7_00bba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_26 :
    b6s2t7_00bba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_27 :
    b6s2t7_00bba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_28 :
    b6s2t7_00bba_odBoxOk 3
      ⟨586, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_29 :
    b6s2t7_00bba_odBoxOk 3
      ⟨587, 588, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_30 :
    b6s2t7_00bba_odBoxOk 3
      ⟨588, 589, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_31 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_32 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1179, 1180, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_33 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_34 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_35 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_36 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_37 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_38 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_39 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_40 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_41 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_42 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1189, 1190, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_43 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1190, 1191, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_44 :
    b6s2t7_00bba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_45 :
    b6s2t7_00bba_odBoxOk 3
      ⟨596, 597, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_46 :
    b6s2t7_00bba_odBoxOk 3
      ⟨597, 598, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_47 :
    b6s2t7_00bba_odBoxOk 3
      ⟨598, 599, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_48 :
    b6s2t7_00bba_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_49 :
    b6s2t7_00bba_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_50 :
    b6s2t7_00bba_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_51 :
    b6s2t7_00bba_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_52 :
    b6s2t7_00bba_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_53 :
    b6s2t7_00bba_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_54 :
    b6s2t7_00bba_odBoxOk 3
      ⟨605, 606, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_55 :
    b6s2t7_00bba_odBoxOk 3
      ⟨606, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_56 :
    b6s2t7_00bba_odBoxOk 3
      ⟨607, 608, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_57 :
    b6s2t7_00bba_odBoxOk 3
      ⟨304, 305, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_58 :
    b6s2t7_00bba_odBoxOk 3
      ⟨305, 306, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_59 :
    b6s2t7_00bba_odBoxOk 3
      ⟨306, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_60 :
    b6s2t7_00bba_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_61 :
    b6s2t7_00bba_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_62 :
    b6s2t7_00bba_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_63 :
    b6s2t7_00bba_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_64 :
    b6s2t7_00bba_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_65 :
    b6s2t7_00bba_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_66 :
    b6s2t7_00bba_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_67 :
    b6s2t7_00bba_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_68 :
    b6s2t7_00bba_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_69 :
    b6s2t7_00bba_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_70 :
    b6s2t7_00bba_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_71 :
    b6s2t7_00bba_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_72 :
    b6s2t7_00bba_odBoxOk 3
      ⟨319, 321, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_73 :
    b6s2t7_00bba_odBoxOk 3
      ⟨321, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_74 :
    b6s2t7_00bba_odBoxOk 3
      ⟨323, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_75 :
    b6s2t7_00bba_odBoxOk 3
      ⟨325, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_76 :
    b6s2t7_00bba_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_77 :
    b6s2t7_00bba_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_78 :
    b6s2t7_00bba_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_79 :
    b6s2t7_00bba_odBoxOk 3
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_80 :
    b6s2t7_00bba_odBoxOk 3
      ⟨335, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_81 :
    b6s2t7_00bba_odBoxOk 3
      ⟨337, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_82 :
    b6s2t7_00bba_odBoxOk 3
      ⟨339, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_83 :
    b6s2t7_00bba_odBoxOk 3
      ⟨341, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_84 :
    b6s2t7_00bba_odBoxOk 3
      ⟨343, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_85 :
    b6s2t7_00bba_odBoxOk 3
      ⟨345, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_86 :
    b6s2t7_00bba_odBoxOk 3
      ⟨347, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_87 :
    b6s2t7_00bba_odBoxOk 3
      ⟨349, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_88 :
    b6s2t7_00bba_odBoxOk 3
      ⟨351, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_89 :
    b6s2t7_00bba_odBoxOk 3
      ⟨353, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_90 :
    b6s2t7_00bba_odBoxOk 3
      ⟨355, 357, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_91 :
    b6s2t7_00bba_odBoxOk 3
      ⟨357, 359, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_92 :
    b6s2t7_00bba_odBoxOk 3
      ⟨359, 361, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_93 :
    b6s2t7_00bba_odBoxOk 3
      ⟨361, 363, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_94 :
    b6s2t7_00bba_odBoxOk 3
      ⟨363, 365, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_95 :
    b6s2t7_00bba_odBoxOk 3
      ⟨365, 367, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_96 :
    b6s2t7_00bba_odBoxOk 3
      ⟨367, 368, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_97 :
    b6s2t7_00bba_odBoxOk 3
      ⟨368, 369, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_98 :
    b6s2t7_00bba_odBoxOk 3
      ⟨369, 370, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_99 :
    b6s2t7_00bba_odBoxOk 3
      ⟨370, 371, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_100 :
    b6s2t7_00bba_odBoxOk 3
      ⟨371, 372, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_101 :
    b6s2t7_00bba_odBoxOk 3
      ⟨372, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_102 :
    b6s2t7_00bba_odBoxOk 3
      ⟨373, 374, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_103 :
    b6s2t7_00bba_odBoxOk 3
      ⟨374, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_104 :
    b6s2t7_00bba_odBoxOk 3
      ⟨375, 376, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_105 :
    b6s2t7_00bba_odBoxOk 3
      ⟨376, 377, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_106 :
    b6s2t7_00bba_odBoxOk 3
      ⟨377, 378, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_107 :
    b6s2t7_00bba_odBoxOk 3
      ⟨378, 379, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_108 :
    b6s2t7_00bba_odBoxOk 3
      ⟨379, 380, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_109 :
    b6s2t7_00bba_odBoxOk 3
      ⟨380, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_110 :
    b6s2t7_00bba_odBoxOk 3
      ⟨381, 382, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_111 :
    b6s2t7_00bba_odBoxOk 3
      ⟨382, 383, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_112 :
    b6s2t7_00bba_odBoxOk 3
      ⟨383, 384, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_113 :
    b6s2t7_00bba_odBoxOk 3
      ⟨384, 385, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_114 :
    b6s2t7_00bba_odBoxOk 3
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_115 :
    b6s2t7_00bba_odBoxOk 3
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_116 :
    b6s2t7_00bba_odBoxOk 3
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_117 :
    b6s2t7_00bba_odBoxOk 3
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_118 :
    b6s2t7_00bba_odBoxOk 3
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_119 :
    b6s2t7_00bba_odBoxOk 3
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_120 :
    b6s2t7_00bba_odBoxOk 3
      ⟨391, 392, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_121 :
    b6s2t7_00bba_odBoxOk 3
      ⟨392, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_122 :
    b6s2t7_00bba_odBoxOk 3
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_123 :
    b6s2t7_00bba_odBoxOk 3
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_124 :
    b6s2t7_00bba_odBoxOk 3
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_125 :
    b6s2t7_00bba_odBoxOk 3
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_126 :
    b6s2t7_00bba_odBoxOk 3
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_127 :
    b6s2t7_00bba_odBoxOk 3
      ⟨199, 200, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_128 :
    b6s2t7_00bba_odBoxOk 3
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_129 :
    b6s2t7_00bba_odBoxOk 3
      ⟨201, 202, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_130 :
    b6s2t7_00bba_odBoxOk 3
      ⟨202, 203, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_131 :
    b6s2t7_00bba_odBoxOk 3
      ⟨203, 204, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_132 :
    b6s2t7_00bba_odBoxOk 3
      ⟨204, 205, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_133 :
    b6s2t7_00bba_odBoxOk 3
      ⟨205, 206, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_134 :
    b6s2t7_00bba_odBoxOk 3
      ⟨206, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_135 :
    b6s2t7_00bba_odBoxOk 3
      ⟨207, 208, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_136 :
    b6s2t7_00bba_odBoxOk 3
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_137 :
    b6s2t7_00bba_odBoxOk 3
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_138 :
    b6s2t7_00bba_odBoxOk 3
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_139 :
    b6s2t7_00bba_odBoxOk 3
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_140 :
    b6s2t7_00bba_odBoxOk 3
      ⟨106, 107, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_141 :
    b6s2t7_00bba_odBoxOk 3
      ⟨107, 108, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_142 :
    b6s2t7_00bba_odBoxOk 3
      ⟨108, 109, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_143 :
    b6s2t7_00bba_odBoxOk 3
      ⟨109, 110, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_144 :
    b6s2t7_00bba_odBoxOk 3
      ⟨110, 111, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_145 :
    b6s2t7_00bba_odBoxOk 3
      ⟨111, 112, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_146 :
    b6s2t7_00bba_odBoxOk 3
      ⟨112, 113, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_147 :
    b6s2t7_00bba_odBoxOk 3
      ⟨113, 114, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_148 :
    b6s2t7_00bba_odBoxOk 3
      ⟨114, 115, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_149 :
    b6s2t7_00bba_odBoxOk 3
      ⟨115, 116, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_150 :
    b6s2t7_00bba_odBoxOk 3
      ⟨116, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_151 :
    b6s2t7_00bba_odBoxOk 3
      ⟨117, 118, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_152 :
    b6s2t7_00bba_odBoxOk 3
      ⟨118, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_153 :
    b6s2t7_00bba_odBoxOk 3
      ⟨119, 120, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_154 :
    b6s2t7_00bba_odBoxOk 3
      ⟨60, 61, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_155 :
    b6s2t7_00bba_odBoxOk 3
      ⟨61, 62, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_156 :
    b6s2t7_00bba_odBoxOk 3
      ⟨62, 63, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_157 :
    b6s2t7_00bba_odBoxOk 3
      ⟨63, 64, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_158 :
    b6s2t7_00bba_odBoxOk 3
      ⟨64, 65, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_159 :
    b6s2t7_00bba_odBoxOk 3
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_160 :
    b6s2t7_00bba_odBoxOk 3
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_161 :
    b6s2t7_00bba_odBoxOk 3
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_162 :
    b6s2t7_00bba_odBoxOk 3
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_163 :
    b6s2t7_00bba_odBoxOk 3
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_164 :
    b6s2t7_00bba_odBoxOk 3
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_165 :
    b6s2t7_00bba_odBoxOk 3
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_166 :
    b6s2t7_00bba_odBoxOk 3
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_167 :
    b6s2t7_00bba_odBoxOk 3
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_168 :
    b6s2t7_00bba_odBoxOk 3
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_169 :
    b6s2t7_00bba_odBoxOk 3
      ⟨75, 76, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_170 :
    b6s2t7_00bba_odBoxOk 3
      ⟨38, 39, 4, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_171 :
    b6s2t7_00bba_odBoxOk 3
      ⟨39, 40, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_172 :
    b6s2t7_00bba_odBoxOk 3
      ⟨40, 41, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_173 :
    b6s2t7_00bba_odBoxOk 3
      ⟨41, 42, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_174 :
    b6s2t7_00bba_odBoxOk 3
      ⟨42, 43, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_175 :
    b6s2t7_00bba_odBoxOk 3
      ⟨43, 44, 4, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_176 :
    b6s2t7_00bba_odBoxOk 3
      ⟨44, 45, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_177 :
    b6s2t7_00bba_odBoxOk 3
      ⟨45, 46, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_178 :
    b6s2t7_00bba_odBoxOk 3
      ⟨46, 47, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_179 :
    b6s2t7_00bba_odBoxOk 3
      ⟨47, 48, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_180 :
    b6s2t7_00bba_odBoxOk 3
      ⟨48, 49, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_181 :
    b6s2t7_00bba_odBoxOk 3
      ⟨49, 50, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_182 :
    b6s2t7_00bba_odBoxOk 3
      ⟨50, 51, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_183 :
    b6s2t7_00bba_odBoxOk 3
      ⟨51, 52, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_184 :
    b6s2t7_00bba_odBoxOk 3
      ⟨52, 53, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_185 :
    b6s2t7_00bba_odBoxOk 3
      ⟨53, 54, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_186 :
    b6s2t7_00bba_odBoxOk 3
      ⟨27, 28, 2, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_187 :
    b6s2t7_00bba_odBoxOk 3
      ⟨28, 29, 2, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_188 :
    b6s2t7_00bba_odBoxOk 3
      ⟨29, 30, 2, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_189 :
    b6s2t7_00bba_odBoxOk 3
      ⟨30, 31, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_190 :
    b6s2t7_00bba_odBoxOk 3
      ⟨31, 32, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_191 :
    b6s2t7_00bba_odBoxOk 3
      ⟨32, 33, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_192 :
    b6s2t7_00bba_odBoxOk 3
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_193 :
    b6s2t7_00bba_odBoxOk 3
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_194 :
    b6s2t7_00bba_odBoxOk 3
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_195 :
    b6s2t7_00bba_odBoxOk 3
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_196 :
    b6s2t7_00bba_odBoxOk 3
      ⟨37, 38, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_197 :
    b6s2t7_00bba_odBoxOk 3
      ⟨38, 39, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_198 :
    b6s2t7_00bba_odBoxOk 3
      ⟨39, 40, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_199 :
    b6s2t7_00bba_odBoxOk 3
      ⟨40, 41, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_200 :
    b6s2t7_00bba_odBoxOk 3
      ⟨41, 43, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_201 :
    b6s2t7_00bba_odBoxOk 3
      ⟨43, 45, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_202 :
    b6s2t7_00bba_odBoxOk 3
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_203 :
    b6s2t7_00bba_odBoxOk 3
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_204 :
    b6s2t7_00bba_odBoxOk 3
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_205 :
    b6s2t7_00bba_odBoxOk 3
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_206 :
    b6s2t7_00bba_odBoxOk 3
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_207 :
    b6s2t7_00bba_odBoxOk 3
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_208 :
    b6s2t7_00bba_odBoxOk 3
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_209 :
    b6s2t7_00bba_odBoxOk 3
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_210 :
    b6s2t7_00bba_odBoxOk 3
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_211 :
    b6s2t7_00bba_odBoxOk 3
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_212 :
    b6s2t7_00bba_odBoxOk 3
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_213 :
    b6s2t7_00bba_odBoxOk 3
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_214 :
    b6s2t7_00bba_odBoxOk 3
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_215 :
    b6s2t7_00bba_odBoxOk 3
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_216 :
    b6s2t7_00bba_odBoxOk 3
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_217 :
    b6s2t7_00bba_odBoxOk 3
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_218 :
    b6s2t7_00bba_odBoxOk 3
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_219 :
    b6s2t7_00bba_odBoxOk 3
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 3
      48 1
      307 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 3
      48 1
      4 1 (b6s2t7_00bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_59 <|
  hr
private theorem b6s2t7_00bba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 3
      48 1
      391 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 3
      48 1
      307 64 (b6s2t7_00bba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_119 <|
  hr
private theorem b6s2t7_00bba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 3
      48 1
      48 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 3
      48 1
      391 64 (b6s2t7_00bba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_179 <|
  hr
private theorem b6s2t7_00bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 3
      48 1
      48 4 b6s2t7_00bba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od3_219 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2t7_00bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 3
      48 1
      4 1 b6s2t7_00bba_od3_boxes = true :=
  b6s2t7_00bba_od3_ok_s0 <|
  b6s2t7_00bba_od3_ok_s1 <|
  b6s2t7_00bba_od3_ok_s2 <|
  b6s2t7_00bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
