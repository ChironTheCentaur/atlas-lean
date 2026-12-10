/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR04bbCore

/-!
# Mixed Odd Chunk 3 for `[0.514625,0.515]x[1.375078,1.375781]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7hbbr_04bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_04bb_od3_0 :
    m7hbbr_04bb_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_1 :
    m7hbbr_04bb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_2 :
    m7hbbr_04bb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_3 :
    m7hbbr_04bb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_4 :
    m7hbbr_04bb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_5 :
    m7hbbr_04bb_odBoxOk 3
      ⟨133, 134, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_6 :
    m7hbbr_04bb_odBoxOk 3
      ⟨134, 135, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_7 :
    m7hbbr_04bb_odBoxOk 3
      ⟨135, 136, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_8 :
    m7hbbr_04bb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_9 :
    m7hbbr_04bb_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_10 :
    m7hbbr_04bb_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_11 :
    m7hbbr_04bb_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_12 :
    m7hbbr_04bb_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_13 :
    m7hbbr_04bb_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_14 :
    m7hbbr_04bb_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_15 :
    m7hbbr_04bb_odBoxOk 3
      ⟨143, 144, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_16 :
    m7hbbr_04bb_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_17 :
    m7hbbr_04bb_odBoxOk 3
      ⟨578, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_18 :
    m7hbbr_04bb_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_19 :
    m7hbbr_04bb_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_20 :
    m7hbbr_04bb_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_21 :
    m7hbbr_04bb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_22 :
    m7hbbr_04bb_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_23 :
    m7hbbr_04bb_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_24 :
    m7hbbr_04bb_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_25 :
    m7hbbr_04bb_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_26 :
    m7hbbr_04bb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_27 :
    m7hbbr_04bb_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_28 :
    m7hbbr_04bb_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_29 :
    m7hbbr_04bb_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_30 :
    m7hbbr_04bb_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_31 :
    m7hbbr_04bb_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_32 :
    m7hbbr_04bb_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_33 :
    m7hbbr_04bb_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_34 :
    m7hbbr_04bb_odBoxOk 3
      ⟨595, 597, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_35 :
    m7hbbr_04bb_odBoxOk 3
      ⟨597, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_36 :
    m7hbbr_04bb_odBoxOk 3
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_37 :
    m7hbbr_04bb_odBoxOk 3
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_38 :
    m7hbbr_04bb_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_39 :
    m7hbbr_04bb_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_40 :
    m7hbbr_04bb_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_41 :
    m7hbbr_04bb_odBoxOk 3
      ⟨609, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_42 :
    m7hbbr_04bb_odBoxOk 3
      ⟨613, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_43 :
    m7hbbr_04bb_odBoxOk 3
      ⟨617, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_44 :
    m7hbbr_04bb_odBoxOk 3
      ⟨621, 625, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_45 :
    m7hbbr_04bb_odBoxOk 3
      ⟨625, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_46 :
    m7hbbr_04bb_odBoxOk 3
      ⟨629, 633, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_47 :
    m7hbbr_04bb_odBoxOk 3
      ⟨633, 637, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_48 :
    m7hbbr_04bb_odBoxOk 3
      ⟨637, 645, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_49 :
    m7hbbr_04bb_odBoxOk 3
      ⟨645, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_50 :
    m7hbbr_04bb_odBoxOk 3
      ⟨653, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_51 :
    m7hbbr_04bb_odBoxOk 3
      ⟨661, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_52 :
    m7hbbr_04bb_odBoxOk 3
      ⟨669, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_53 :
    m7hbbr_04bb_odBoxOk 3
      ⟨677, 685, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_54 :
    m7hbbr_04bb_odBoxOk 3
      ⟨685, 693, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_55 :
    m7hbbr_04bb_odBoxOk 3
      ⟨693, 701, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_56 :
    m7hbbr_04bb_odBoxOk 3
      ⟨701, 709, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_57 :
    m7hbbr_04bb_odBoxOk 3
      ⟨709, 725, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_58 :
    m7hbbr_04bb_odBoxOk 3
      ⟨725, 741, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_59 :
    m7hbbr_04bb_odBoxOk 3
      ⟨741, 757, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_60 :
    m7hbbr_04bb_odBoxOk 3
      ⟨757, 773, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_61 :
    m7hbbr_04bb_odBoxOk 3
      ⟨773, 789, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_62 :
    m7hbbr_04bb_odBoxOk 3
      ⟨789, 805, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_63 :
    m7hbbr_04bb_odBoxOk 3
      ⟨805, 821, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_64 :
    m7hbbr_04bb_odBoxOk 3
      ⟨821, 837, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_65 :
    m7hbbr_04bb_odBoxOk 3
      ⟨837, 853, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_66 :
    m7hbbr_04bb_odBoxOk 3
      ⟨853, 869, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_67 :
    m7hbbr_04bb_odBoxOk 3
      ⟨869, 885, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_68 :
    m7hbbr_04bb_odBoxOk 3
      ⟨885, 901, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_69 :
    m7hbbr_04bb_odBoxOk 3
      ⟨901, 917, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_70 :
    m7hbbr_04bb_odBoxOk 3
      ⟨917, 933, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_71 :
    m7hbbr_04bb_odBoxOk 3
      ⟨933, 965, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_72 :
    m7hbbr_04bb_odBoxOk 3
      ⟨965, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_73 :
    m7hbbr_04bb_odBoxOk 3
      ⟨997, 1029, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_74 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1029, 1061, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_75 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1061, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_76 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1093, 1125, 128, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_77 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1125, 1157, 128, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_78 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1157, 1189, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_79 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1189, 1221, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_80 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1221, 1253, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_81 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1253, 1285, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_82 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1285, 1317, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_83 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1317, 1349, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_84 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1349, 1381, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_85 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1381, 1413, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_86 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1413, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_87 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1477, 1541, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_88 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1541, 1605, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_89 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1605, 1669, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_90 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1669, 1733, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_91 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1733, 1797, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_92 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1797, 1861, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_93 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1861, 1925, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_94 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1925, 1989, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_95 :
    m7hbbr_04bb_odBoxOk 3
      ⟨1989, 2053, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_96 :
    m7hbbr_04bb_odBoxOk 3
      ⟨2053, 2117, 128, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_97 :
    m7hbbr_04bb_odBoxOk 3
      ⟨2117, 2181, 128, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_98 :
    m7hbbr_04bb_odBoxOk 3
      ⟨2181, 2309, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_99 :
    m7hbbr_04bb_odBoxOk 3
      ⟨2309, 2437, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_100 :
    m7hbbr_04bb_odBoxOk 3
      ⟨2437, 2565, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_101 :
    m7hbbr_04bb_odBoxOk 3
      ⟨2565, 2693, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_102 :
    m7hbbr_04bb_odBoxOk 3
      ⟨2693, 2821, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_103 :
    m7hbbr_04bb_odBoxOk 3
      ⟨2821, 2949, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_104 :
    m7hbbr_04bb_odBoxOk 3
      ⟨2949, 3077, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_105 :
    m7hbbr_04bb_odBoxOk 3
      ⟨3077, 3205, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_106 :
    m7hbbr_04bb_odBoxOk 3
      ⟨3205, 3333, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_107 :
    m7hbbr_04bb_odBoxOk 3
      ⟨3333, 3461, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_108 :
    m7hbbr_04bb_odBoxOk 3
      ⟨3461, 3589, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_109 :
    m7hbbr_04bb_odBoxOk 3
      ⟨3589, 3845, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_110 :
    m7hbbr_04bb_odBoxOk 3
      ⟨3845, 4101, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_111 :
    m7hbbr_04bb_odBoxOk 3
      ⟨4101, 4357, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_112 :
    m7hbbr_04bb_odBoxOk 3
      ⟨4357, 4613, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_113 :
    m7hbbr_04bb_odBoxOk 3
      ⟨4613, 4869, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_114 :
    m7hbbr_04bb_odBoxOk 3
      ⟨4869, 5125, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_115 :
    m7hbbr_04bb_odBoxOk 3
      ⟨5125, 5381, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_116 :
    m7hbbr_04bb_odBoxOk 3
      ⟨5381, 5637, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_117 :
    m7hbbr_04bb_odBoxOk 3
      ⟨11274, 11781, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_118 :
    m7hbbr_04bb_odBoxOk 3
      ⟨11781, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 3
      48 1
      757 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 3
      48 1
      4 1 (m7hbbr_04bb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_59 <|
  hr
private theorem m7hbbr_04bb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 3
      48 1
      757 128 m7hbbr_04bb_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od3_118 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_04bb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 3
      48 1
      4 1 m7hbbr_04bb_od3_boxes = true :=
  m7hbbr_04bb_od3_ok_s0 <|
  m7hbbr_04bb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
