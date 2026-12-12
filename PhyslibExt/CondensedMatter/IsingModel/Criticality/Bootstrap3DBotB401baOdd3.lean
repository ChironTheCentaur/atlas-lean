/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB401baCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.5177]x[1.3275,1.33]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b4_01ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_01ba_od3_0 :
    b4_01ba_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_1 :
    b4_01ba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_2 :
    b4_01ba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_3 :
    b4_01ba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_4 :
    b4_01ba_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_5 :
    b4_01ba_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_6 :
    b4_01ba_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_7 :
    b4_01ba_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_8 :
    b4_01ba_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_9 :
    b4_01ba_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_10 :
    b4_01ba_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_11 :
    b4_01ba_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_12 :
    b4_01ba_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_13 :
    b4_01ba_odBoxOk 3
      ⟨277, 278, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_14 :
    b4_01ba_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_15 :
    b4_01ba_odBoxOk 3
      ⟨558, 559, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_16 :
    b4_01ba_odBoxOk 3
      ⟨559, 560, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_17 :
    b4_01ba_odBoxOk 3
      ⟨560, 561, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_18 :
    b4_01ba_odBoxOk 3
      ⟨561, 562, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_19 :
    b4_01ba_odBoxOk 3
      ⟨562, 563, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_20 :
    b4_01ba_odBoxOk 3
      ⟨563, 564, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_21 :
    b4_01ba_odBoxOk 3
      ⟨564, 565, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_22 :
    b4_01ba_odBoxOk 3
      ⟨565, 566, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_23 :
    b4_01ba_odBoxOk 3
      ⟨566, 567, 128, 44, 17, 5, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_24 :
    b4_01ba_odBoxOk 3
      ⟨567, 568, 128, 44, 17, 5, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_25 :
    b4_01ba_odBoxOk 3
      ⟨568, 569, 128, 44, 17, 5, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_26 :
    b4_01ba_odBoxOk 3
      ⟨569, 570, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_27 :
    b4_01ba_odBoxOk 3
      ⟨570, 571, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_28 :
    b4_01ba_odBoxOk 3
      ⟨571, 572, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_29 :
    b4_01ba_odBoxOk 3
      ⟨572, 573, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_30 :
    b4_01ba_odBoxOk 3
      ⟨573, 574, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_31 :
    b4_01ba_odBoxOk 3
      ⟨574, 575, 128, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_32 :
    b4_01ba_odBoxOk 3
      ⟨575, 576, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_33 :
    b4_01ba_odBoxOk 3
      ⟨576, 577, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_34 :
    b4_01ba_odBoxOk 3
      ⟨577, 578, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_35 :
    b4_01ba_odBoxOk 3
      ⟨578, 579, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_36 :
    b4_01ba_odBoxOk 3
      ⟨579, 580, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_37 :
    b4_01ba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_38 :
    b4_01ba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_39 :
    b4_01ba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_40 :
    b4_01ba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_41 :
    b4_01ba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_42 :
    b4_01ba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_43 :
    b4_01ba_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_44 :
    b4_01ba_odBoxOk 3
      ⟨587, 589, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_45 :
    b4_01ba_odBoxOk 3
      ⟨589, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_46 :
    b4_01ba_odBoxOk 3
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_47 :
    b4_01ba_odBoxOk 3
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_48 :
    b4_01ba_odBoxOk 3
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_49 :
    b4_01ba_odBoxOk 3
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_50 :
    b4_01ba_odBoxOk 3
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_51 :
    b4_01ba_odBoxOk 3
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_52 :
    b4_01ba_odBoxOk 3
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_53 :
    b4_01ba_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_54 :
    b4_01ba_odBoxOk 3
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_55 :
    b4_01ba_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_56 :
    b4_01ba_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_57 :
    b4_01ba_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_58 :
    b4_01ba_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_59 :
    b4_01ba_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_60 :
    b4_01ba_odBoxOk 3
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_61 :
    b4_01ba_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_62 :
    b4_01ba_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_63 :
    b4_01ba_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_64 :
    b4_01ba_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_65 :
    b4_01ba_odBoxOk 3
      ⟨629, 633, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_66 :
    b4_01ba_odBoxOk 3
      ⟨633, 637, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_67 :
    b4_01ba_odBoxOk 3
      ⟨637, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_68 :
    b4_01ba_odBoxOk 3
      ⟨641, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_69 :
    b4_01ba_odBoxOk 3
      ⟨645, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_70 :
    b4_01ba_odBoxOk 3
      ⟨649, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_71 :
    b4_01ba_odBoxOk 3
      ⟨653, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_72 :
    b4_01ba_odBoxOk 3
      ⟨657, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_73 :
    b4_01ba_odBoxOk 3
      ⟨661, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_74 :
    b4_01ba_odBoxOk 3
      ⟨665, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_75 :
    b4_01ba_odBoxOk 3
      ⟨669, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_76 :
    b4_01ba_odBoxOk 3
      ⟨673, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_77 :
    b4_01ba_odBoxOk 3
      ⟨677, 681, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_78 :
    b4_01ba_odBoxOk 3
      ⟨681, 685, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_79 :
    b4_01ba_odBoxOk 3
      ⟨685, 689, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_80 :
    b4_01ba_odBoxOk 3
      ⟨689, 693, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_81 :
    b4_01ba_odBoxOk 3
      ⟨693, 697, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_82 :
    b4_01ba_odBoxOk 3
      ⟨697, 705, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_83 :
    b4_01ba_odBoxOk 3
      ⟨705, 713, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_84 :
    b4_01ba_odBoxOk 3
      ⟨713, 721, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_85 :
    b4_01ba_odBoxOk 3
      ⟨721, 729, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_86 :
    b4_01ba_odBoxOk 3
      ⟨729, 737, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_87 :
    b4_01ba_odBoxOk 3
      ⟨737, 745, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_88 :
    b4_01ba_odBoxOk 3
      ⟨745, 753, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_89 :
    b4_01ba_odBoxOk 3
      ⟨753, 761, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_90 :
    b4_01ba_odBoxOk 3
      ⟨761, 769, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_91 :
    b4_01ba_odBoxOk 3
      ⟨769, 777, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_92 :
    b4_01ba_odBoxOk 3
      ⟨777, 785, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_93 :
    b4_01ba_odBoxOk 3
      ⟨785, 793, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_94 :
    b4_01ba_odBoxOk 3
      ⟨793, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_95 :
    b4_01ba_odBoxOk 3
      ⟨809, 825, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_96 :
    b4_01ba_odBoxOk 3
      ⟨825, 841, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_97 :
    b4_01ba_odBoxOk 3
      ⟨841, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_98 :
    b4_01ba_odBoxOk 3
      ⟨857, 873, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_99 :
    b4_01ba_odBoxOk 3
      ⟨873, 889, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_100 :
    b4_01ba_odBoxOk 3
      ⟨889, 905, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_101 :
    b4_01ba_odBoxOk 3
      ⟨905, 921, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_102 :
    b4_01ba_odBoxOk 3
      ⟨921, 937, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_103 :
    b4_01ba_odBoxOk 3
      ⟨937, 953, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_104 :
    b4_01ba_odBoxOk 3
      ⟨953, 969, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_105 :
    b4_01ba_odBoxOk 3
      ⟨969, 985, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_106 :
    b4_01ba_odBoxOk 3
      ⟨985, 1001, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_107 :
    b4_01ba_odBoxOk 3
      ⟨1001, 1017, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_108 :
    b4_01ba_odBoxOk 3
      ⟨1017, 1033, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_109 :
    b4_01ba_odBoxOk 3
      ⟨1033, 1049, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_110 :
    b4_01ba_odBoxOk 3
      ⟨1049, 1081, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_111 :
    b4_01ba_odBoxOk 3
      ⟨1081, 1113, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_112 :
    b4_01ba_odBoxOk 3
      ⟨1113, 1145, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_113 :
    b4_01ba_odBoxOk 3
      ⟨1145, 1177, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_114 :
    b4_01ba_odBoxOk 3
      ⟨1177, 1209, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_115 :
    b4_01ba_odBoxOk 3
      ⟨1209, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_116 :
    b4_01ba_odBoxOk 3
      ⟨1241, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_117 :
    b4_01ba_odBoxOk 3
      ⟨1273, 1305, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_118 :
    b4_01ba_odBoxOk 3
      ⟨1305, 1337, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_119 :
    b4_01ba_odBoxOk 3
      ⟨1337, 1369, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_120 :
    b4_01ba_odBoxOk 3
      ⟨1369, 1401, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_121 :
    b4_01ba_odBoxOk 3
      ⟨1401, 1433, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_122 :
    b4_01ba_odBoxOk 3
      ⟨1433, 1465, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_123 :
    b4_01ba_odBoxOk 3
      ⟨1465, 1497, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_124 :
    b4_01ba_odBoxOk 3
      ⟨1497, 1529, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_125 :
    b4_01ba_odBoxOk 3
      ⟨1529, 1561, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_126 :
    b4_01ba_odBoxOk 3
      ⟨1561, 1593, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_127 :
    b4_01ba_odBoxOk 3
      ⟨1593, 1625, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_128 :
    b4_01ba_odBoxOk 3
      ⟨1625, 1657, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_129 :
    b4_01ba_odBoxOk 3
      ⟨1657, 1721, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_130 :
    b4_01ba_odBoxOk 3
      ⟨1721, 1785, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_131 :
    b4_01ba_odBoxOk 3
      ⟨1785, 1849, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_132 :
    b4_01ba_odBoxOk 3
      ⟨1849, 1913, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_133 :
    b4_01ba_odBoxOk 3
      ⟨1913, 1977, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_134 :
    b4_01ba_odBoxOk 3
      ⟨1977, 2041, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_135 :
    b4_01ba_odBoxOk 3
      ⟨2041, 2105, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_136 :
    b4_01ba_odBoxOk 3
      ⟨2105, 2169, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_137 :
    b4_01ba_odBoxOk 3
      ⟨2169, 2233, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_138 :
    b4_01ba_odBoxOk 3
      ⟨2233, 2297, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_139 :
    b4_01ba_odBoxOk 3
      ⟨2297, 2361, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_140 :
    b4_01ba_odBoxOk 3
      ⟨2361, 2489, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_141 :
    b4_01ba_odBoxOk 3
      ⟨2489, 2617, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_142 :
    b4_01ba_odBoxOk 3
      ⟨2617, 2745, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_143 :
    b4_01ba_odBoxOk 3
      ⟨2745, 2873, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_144 :
    b4_01ba_odBoxOk 3
      ⟨2873, 3001, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_145 :
    b4_01ba_odBoxOk 3
      ⟨3001, 3129, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_146 :
    b4_01ba_odBoxOk 3
      ⟨3129, 3257, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_147 :
    b4_01ba_odBoxOk 3
      ⟨3257, 3385, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_148 :
    b4_01ba_odBoxOk 3
      ⟨3385, 3513, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_149 :
    b4_01ba_odBoxOk 3
      ⟨3513, 3769, 128, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_150 :
    b4_01ba_odBoxOk 3
      ⟨3769, 4025, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_151 :
    b4_01ba_odBoxOk 3
      ⟨4025, 4281, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_152 :
    b4_01ba_odBoxOk 3
      ⟨4281, 4537, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_153 :
    b4_01ba_odBoxOk 3
      ⟨4537, 4793, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_154 :
    b4_01ba_odBoxOk 3
      ⟨4793, 5049, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_155 :
    b4_01ba_odBoxOk 3
      ⟨5049, 5305, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_156 :
    b4_01ba_odBoxOk 3
      ⟨5305, 5561, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_157 :
    b4_01ba_odBoxOk 3
      ⟨5561, 5817, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_158 :
    b4_01ba_odBoxOk 3
      ⟨5817, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01ba_pPos b4_01ba_pNeg b4_01ba_pPosCol b4_01ba_pNegCol
      5170 5177 13275 13300 10000 3
      48 1
      619 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01ba_pPos b4_01ba_pNeg b4_01ba_pPosCol b4_01ba_pNegCol
      5170 5177 13275 13300 10000 3
      48 1
      4 1 (b4_01ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_59 <|
  hr
private theorem b4_01ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01ba_pPos b4_01ba_pNeg b4_01ba_pPosCol b4_01ba_pNegCol
      5170 5177 13275 13300 10000 3
      48 1
      1369 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01ba_pPos b4_01ba_pNeg b4_01ba_pPosCol b4_01ba_pNegCol
      5170 5177 13275 13300 10000 3
      48 1
      619 128 (b4_01ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_119 <|
  hr
private theorem b4_01ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01ba_pPos b4_01ba_pNeg b4_01ba_pPosCol b4_01ba_pNegCol
      5170 5177 13275 13300 10000 3
      48 1
      1369 128 b4_01ba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01ba_od3_158 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_01ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01ba_pPos b4_01ba_pNeg b4_01ba_pPosCol b4_01ba_pNegCol
      5170 5177 13275 13300 10000 3
      48 1
      4 1 b4_01ba_od3_boxes = true :=
  b4_01ba_od3_ok_s0 <|
  b4_01ba_od3_ok_s1 <|
  b4_01ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
