/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15aCore

/-!
# Mixed Odd Chunk 3 for `[0.515,0.516]x[1.275,1.2775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m8a_15a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_15a_od3_0 :
    m8a_15a_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_1 :
    m8a_15a_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_2 :
    m8a_15a_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_3 :
    m8a_15a_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_4 :
    m8a_15a_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_5 :
    m8a_15a_odBoxOk 3
      ⟨67, 68, 16, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_6 :
    m8a_15a_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_7 :
    m8a_15a_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_8 :
    m8a_15a_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_9 :
    m8a_15a_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_10 :
    m8a_15a_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_11 :
    m8a_15a_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_12 :
    m8a_15a_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_13 :
    m8a_15a_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_14 :
    m8a_15a_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_15 :
    m8a_15a_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_16 :
    m8a_15a_odBoxOk 3
      ⟨290, 291, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_17 :
    m8a_15a_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_18 :
    m8a_15a_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_19 :
    m8a_15a_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_20 :
    m8a_15a_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_21 :
    m8a_15a_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_22 :
    m8a_15a_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_23 :
    m8a_15a_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_24 :
    m8a_15a_odBoxOk 3
      ⟨589, 591, 128, 44, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_25 :
    m8a_15a_odBoxOk 3
      ⟨591, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_26 :
    m8a_15a_odBoxOk 3
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_27 :
    m8a_15a_odBoxOk 3
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_28 :
    m8a_15a_odBoxOk 3
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_29 :
    m8a_15a_odBoxOk 3
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_30 :
    m8a_15a_odBoxOk 3
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_31 :
    m8a_15a_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_32 :
    m8a_15a_odBoxOk 3
      ⟨605, 609, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_33 :
    m8a_15a_odBoxOk 3
      ⟨609, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_34 :
    m8a_15a_odBoxOk 3
      ⟨613, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_35 :
    m8a_15a_odBoxOk 3
      ⟨617, 621, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_36 :
    m8a_15a_odBoxOk 3
      ⟨621, 625, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_37 :
    m8a_15a_odBoxOk 3
      ⟨625, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_38 :
    m8a_15a_odBoxOk 3
      ⟨629, 633, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_39 :
    m8a_15a_odBoxOk 3
      ⟨633, 637, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_40 :
    m8a_15a_odBoxOk 3
      ⟨637, 645, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_41 :
    m8a_15a_odBoxOk 3
      ⟨645, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_42 :
    m8a_15a_odBoxOk 3
      ⟨653, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_43 :
    m8a_15a_odBoxOk 3
      ⟨661, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_44 :
    m8a_15a_odBoxOk 3
      ⟨669, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_45 :
    m8a_15a_odBoxOk 3
      ⟨677, 685, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_46 :
    m8a_15a_odBoxOk 3
      ⟨685, 693, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_47 :
    m8a_15a_odBoxOk 3
      ⟨693, 701, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_48 :
    m8a_15a_odBoxOk 3
      ⟨701, 709, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_49 :
    m8a_15a_odBoxOk 3
      ⟨709, 717, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_50 :
    m8a_15a_odBoxOk 3
      ⟨717, 725, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_51 :
    m8a_15a_odBoxOk 3
      ⟨725, 733, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_52 :
    m8a_15a_odBoxOk 3
      ⟨733, 741, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_53 :
    m8a_15a_odBoxOk 3
      ⟨741, 749, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_54 :
    m8a_15a_odBoxOk 3
      ⟨749, 765, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_55 :
    m8a_15a_odBoxOk 3
      ⟨765, 781, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_56 :
    m8a_15a_odBoxOk 3
      ⟨781, 797, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_57 :
    m8a_15a_odBoxOk 3
      ⟨797, 813, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_58 :
    m8a_15a_odBoxOk 3
      ⟨813, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_59 :
    m8a_15a_odBoxOk 3
      ⟨829, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_60 :
    m8a_15a_odBoxOk 3
      ⟨845, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_61 :
    m8a_15a_odBoxOk 3
      ⟨861, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_62 :
    m8a_15a_odBoxOk 3
      ⟨877, 893, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_63 :
    m8a_15a_odBoxOk 3
      ⟨893, 909, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_64 :
    m8a_15a_odBoxOk 3
      ⟨909, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_65 :
    m8a_15a_odBoxOk 3
      ⟨925, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_66 :
    m8a_15a_odBoxOk 3
      ⟨941, 957, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_67 :
    m8a_15a_odBoxOk 3
      ⟨957, 973, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_68 :
    m8a_15a_odBoxOk 3
      ⟨973, 989, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_69 :
    m8a_15a_odBoxOk 3
      ⟨989, 1005, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_70 :
    m8a_15a_odBoxOk 3
      ⟨1005, 1013, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_71 :
    m8a_15a_odBoxOk 3
      ⟨1013, 1021, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_72 :
    m8a_15a_odBoxOk 3
      ⟨1021, 1029, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_73 :
    m8a_15a_odBoxOk 3
      ⟨1029, 1037, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_74 :
    m8a_15a_odBoxOk 3
      ⟨1037, 1045, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_75 :
    m8a_15a_odBoxOk 3
      ⟨1045, 1053, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_76 :
    m8a_15a_odBoxOk 3
      ⟨1053, 1061, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_77 :
    m8a_15a_odBoxOk 3
      ⟨1061, 1069, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_78 :
    m8a_15a_odBoxOk 3
      ⟨1069, 1077, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_79 :
    m8a_15a_odBoxOk 3
      ⟨1077, 1093, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_80 :
    m8a_15a_odBoxOk 3
      ⟨1093, 1109, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_81 :
    m8a_15a_odBoxOk 3
      ⟨1109, 1125, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_82 :
    m8a_15a_odBoxOk 3
      ⟨1125, 1141, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_83 :
    m8a_15a_odBoxOk 3
      ⟨1141, 1157, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_84 :
    m8a_15a_odBoxOk 3
      ⟨1157, 1173, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_85 :
    m8a_15a_odBoxOk 3
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_86 :
    m8a_15a_odBoxOk 3
      ⟨1189, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_87 :
    m8a_15a_odBoxOk 3
      ⟨1205, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_88 :
    m8a_15a_odBoxOk 3
      ⟨1221, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_89 :
    m8a_15a_odBoxOk 3
      ⟨1237, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_90 :
    m8a_15a_odBoxOk 3
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_91 :
    m8a_15a_odBoxOk 3
      ⟨1269, 1285, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_92 :
    m8a_15a_odBoxOk 3
      ⟨1285, 1301, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_93 :
    m8a_15a_odBoxOk 3
      ⟨1301, 1317, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_94 :
    m8a_15a_odBoxOk 3
      ⟨1317, 1333, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_95 :
    m8a_15a_odBoxOk 3
      ⟨1333, 1349, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_96 :
    m8a_15a_odBoxOk 3
      ⟨1349, 1381, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_97 :
    m8a_15a_odBoxOk 3
      ⟨1381, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_98 :
    m8a_15a_odBoxOk 3
      ⟨1413, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_99 :
    m8a_15a_odBoxOk 3
      ⟨1445, 1477, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_100 :
    m8a_15a_odBoxOk 3
      ⟨1477, 1509, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_101 :
    m8a_15a_odBoxOk 3
      ⟨1509, 1541, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_102 :
    m8a_15a_odBoxOk 3
      ⟨1541, 1573, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_103 :
    m8a_15a_odBoxOk 3
      ⟨1573, 1605, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_104 :
    m8a_15a_odBoxOk 3
      ⟨1605, 1637, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_105 :
    m8a_15a_odBoxOk 3
      ⟨1637, 1669, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_106 :
    m8a_15a_odBoxOk 3
      ⟨1669, 1701, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_107 :
    m8a_15a_odBoxOk 3
      ⟨1701, 1733, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_108 :
    m8a_15a_odBoxOk 3
      ⟨1733, 1765, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_109 :
    m8a_15a_odBoxOk 3
      ⟨1765, 1829, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_110 :
    m8a_15a_odBoxOk 3
      ⟨1829, 1893, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_111 :
    m8a_15a_odBoxOk 3
      ⟨1893, 1957, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_112 :
    m8a_15a_odBoxOk 3
      ⟨1957, 2021, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_113 :
    m8a_15a_odBoxOk 3
      ⟨2021, 2085, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_114 :
    m8a_15a_odBoxOk 3
      ⟨2085, 2149, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_115 :
    m8a_15a_odBoxOk 3
      ⟨2149, 2213, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_116 :
    m8a_15a_odBoxOk 3
      ⟨2213, 2277, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_117 :
    m8a_15a_odBoxOk 3
      ⟨2277, 2341, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_118 :
    m8a_15a_odBoxOk 3
      ⟨2341, 2405, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_119 :
    m8a_15a_odBoxOk 3
      ⟨2405, 2469, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_120 :
    m8a_15a_odBoxOk 3
      ⟨2469, 2533, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_121 :
    m8a_15a_odBoxOk 3
      ⟨2533, 2597, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_122 :
    m8a_15a_odBoxOk 3
      ⟨2597, 2661, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_123 :
    m8a_15a_odBoxOk 3
      ⟨2661, 2789, 128, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_124 :
    m8a_15a_odBoxOk 3
      ⟨2789, 2917, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_125 :
    m8a_15a_odBoxOk 3
      ⟨2917, 3045, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_126 :
    m8a_15a_odBoxOk 3
      ⟨3045, 3173, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_127 :
    m8a_15a_odBoxOk 3
      ⟨3173, 3301, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_128 :
    m8a_15a_odBoxOk 3
      ⟨3301, 3429, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_129 :
    m8a_15a_odBoxOk 3
      ⟨3429, 3557, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_130 :
    m8a_15a_odBoxOk 3
      ⟨3557, 3685, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_131 :
    m8a_15a_odBoxOk 3
      ⟨3685, 3813, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_132 :
    m8a_15a_odBoxOk 3
      ⟨3813, 3941, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_133 :
    m8a_15a_odBoxOk 3
      ⟨3941, 4069, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_134 :
    m8a_15a_odBoxOk 3
      ⟨4069, 4197, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_135 :
    m8a_15a_odBoxOk 3
      ⟨4197, 4325, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_136 :
    m8a_15a_odBoxOk 3
      ⟨4325, 4453, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_137 :
    m8a_15a_odBoxOk 3
      ⟨4453, 4709, 128, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_138 :
    m8a_15a_odBoxOk 3
      ⟨4709, 4965, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_139 :
    m8a_15a_odBoxOk 3
      ⟨4965, 5221, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_140 :
    m8a_15a_odBoxOk 3
      ⟨5221, 5477, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_141 :
    m8a_15a_odBoxOk 3
      ⟨5477, 5733, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_142 :
    m8a_15a_odBoxOk 3
      ⟨11466, 11877, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_143 :
    m8a_15a_odBoxOk 3
      ⟨11877, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15a_pPos m8a_15a_pNeg m8a_15a_pPosCol m8a_15a_pNegCol
      1030 1032 2550 2555 2000 3
      48 1
      845 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15a_pPos m8a_15a_pNeg m8a_15a_pPosCol m8a_15a_pNegCol
      1030 1032 2550 2555 2000 3
      48 1
      4 1 (m8a_15a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_59 <|
  hr
private theorem m8a_15a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15a_pPos m8a_15a_pNeg m8a_15a_pPosCol m8a_15a_pNegCol
      1030 1032 2550 2555 2000 3
      48 1
      2469 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15a_pPos m8a_15a_pNeg m8a_15a_pPosCol m8a_15a_pNegCol
      1030 1032 2550 2555 2000 3
      48 1
      845 128 (m8a_15a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_119 <|
  hr
private theorem m8a_15a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15a_pPos m8a_15a_pNeg m8a_15a_pPosCol m8a_15a_pNegCol
      1030 1032 2550 2555 2000 3
      48 1
      2469 128 m8a_15a_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15a_od3_143 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_15a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15a_pPos m8a_15a_pNeg m8a_15a_pPosCol m8a_15a_pNegCol
      1030 1032 2550 2555 2000 3
      48 1
      4 1 m8a_15a_od3_boxes = true :=
  m8a_15a_od3_ok_s0 <|
  m8a_15a_od3_ok_s1 <|
  m8a_15a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
