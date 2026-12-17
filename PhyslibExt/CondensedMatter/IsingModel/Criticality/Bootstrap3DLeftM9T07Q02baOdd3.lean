/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q02baCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.51675]x[1.3975,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t07q_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_02ba_od3_0 :
    m9t07q_02ba_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_1 :
    m9t07q_02ba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_2 :
    m9t07q_02ba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_3 :
    m9t07q_02ba_odBoxOk 3
      ⟨131, 132, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_4 :
    m9t07q_02ba_odBoxOk 3
      ⟨66, 67, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_5 :
    m9t07q_02ba_odBoxOk 3
      ⟨67, 68, 16, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_6 :
    m9t07q_02ba_odBoxOk 3
      ⟨136, 137, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_7 :
    m9t07q_02ba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_8 :
    m9t07q_02ba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_9 :
    m9t07q_02ba_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_10 :
    m9t07q_02ba_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_11 :
    m9t07q_02ba_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_12 :
    m9t07q_02ba_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_13 :
    m9t07q_02ba_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_14 :
    m9t07q_02ba_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_15 :
    m9t07q_02ba_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_16 :
    m9t07q_02ba_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_17 :
    m9t07q_02ba_odBoxOk 3
      ⟨291, 292, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_18 :
    m9t07q_02ba_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_19 :
    m9t07q_02ba_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_20 :
    m9t07q_02ba_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_21 :
    m9t07q_02ba_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_22 :
    m9t07q_02ba_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_23 :
    m9t07q_02ba_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_24 :
    m9t07q_02ba_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_25 :
    m9t07q_02ba_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_26 :
    m9t07q_02ba_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_27 :
    m9t07q_02ba_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_28 :
    m9t07q_02ba_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_29 :
    m9t07q_02ba_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_30 :
    m9t07q_02ba_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_31 :
    m9t07q_02ba_odBoxOk 3
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_32 :
    m9t07q_02ba_odBoxOk 3
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_33 :
    m9t07q_02ba_odBoxOk 3
      ⟨599, 601, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_34 :
    m9t07q_02ba_odBoxOk 3
      ⟨601, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_35 :
    m9t07q_02ba_odBoxOk 3
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_36 :
    m9t07q_02ba_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_37 :
    m9t07q_02ba_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_38 :
    m9t07q_02ba_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_39 :
    m9t07q_02ba_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_40 :
    m9t07q_02ba_odBoxOk 3
      ⟨613, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_41 :
    m9t07q_02ba_odBoxOk 3
      ⟨617, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_42 :
    m9t07q_02ba_odBoxOk 3
      ⟨621, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_43 :
    m9t07q_02ba_odBoxOk 3
      ⟨625, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_44 :
    m9t07q_02ba_odBoxOk 3
      ⟨629, 633, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_45 :
    m9t07q_02ba_odBoxOk 3
      ⟨633, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_46 :
    m9t07q_02ba_odBoxOk 3
      ⟨637, 641, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_47 :
    m9t07q_02ba_odBoxOk 3
      ⟨641, 645, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_48 :
    m9t07q_02ba_odBoxOk 3
      ⟨645, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_49 :
    m9t07q_02ba_odBoxOk 3
      ⟨653, 661, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_50 :
    m9t07q_02ba_odBoxOk 3
      ⟨661, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_51 :
    m9t07q_02ba_odBoxOk 3
      ⟨669, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_52 :
    m9t07q_02ba_odBoxOk 3
      ⟨677, 685, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_53 :
    m9t07q_02ba_odBoxOk 3
      ⟨685, 693, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_54 :
    m9t07q_02ba_odBoxOk 3
      ⟨693, 701, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_55 :
    m9t07q_02ba_odBoxOk 3
      ⟨701, 709, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_56 :
    m9t07q_02ba_odBoxOk 3
      ⟨709, 717, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_57 :
    m9t07q_02ba_odBoxOk 3
      ⟨717, 725, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_58 :
    m9t07q_02ba_odBoxOk 3
      ⟨725, 741, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_59 :
    m9t07q_02ba_odBoxOk 3
      ⟨741, 757, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_60 :
    m9t07q_02ba_odBoxOk 3
      ⟨757, 773, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_61 :
    m9t07q_02ba_odBoxOk 3
      ⟨773, 789, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_62 :
    m9t07q_02ba_odBoxOk 3
      ⟨789, 805, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_63 :
    m9t07q_02ba_odBoxOk 3
      ⟨805, 821, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_64 :
    m9t07q_02ba_odBoxOk 3
      ⟨821, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_65 :
    m9t07q_02ba_odBoxOk 3
      ⟨837, 853, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_66 :
    m9t07q_02ba_odBoxOk 3
      ⟨853, 869, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_67 :
    m9t07q_02ba_odBoxOk 3
      ⟨869, 885, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_68 :
    m9t07q_02ba_odBoxOk 3
      ⟨885, 901, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_69 :
    m9t07q_02ba_odBoxOk 3
      ⟨901, 917, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_70 :
    m9t07q_02ba_odBoxOk 3
      ⟨917, 933, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_71 :
    m9t07q_02ba_odBoxOk 3
      ⟨933, 949, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_72 :
    m9t07q_02ba_odBoxOk 3
      ⟨949, 965, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_73 :
    m9t07q_02ba_odBoxOk 3
      ⟨965, 981, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_74 :
    m9t07q_02ba_odBoxOk 3
      ⟨981, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_75 :
    m9t07q_02ba_odBoxOk 3
      ⟨997, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_76 :
    m9t07q_02ba_odBoxOk 3
      ⟨1013, 1029, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_77 :
    m9t07q_02ba_odBoxOk 3
      ⟨1029, 1045, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_78 :
    m9t07q_02ba_odBoxOk 3
      ⟨1045, 1061, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_79 :
    m9t07q_02ba_odBoxOk 3
      ⟨1061, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_80 :
    m9t07q_02ba_odBoxOk 3
      ⟨1077, 1093, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_81 :
    m9t07q_02ba_odBoxOk 3
      ⟨1093, 1109, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_82 :
    m9t07q_02ba_odBoxOk 3
      ⟨1109, 1125, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_83 :
    m9t07q_02ba_odBoxOk 3
      ⟨1125, 1133, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_84 :
    m9t07q_02ba_odBoxOk 3
      ⟨1133, 1141, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_85 :
    m9t07q_02ba_odBoxOk 3
      ⟨1141, 1149, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_86 :
    m9t07q_02ba_odBoxOk 3
      ⟨1149, 1157, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_87 :
    m9t07q_02ba_odBoxOk 3
      ⟨1157, 1165, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_88 :
    m9t07q_02ba_odBoxOk 3
      ⟨1165, 1173, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_89 :
    m9t07q_02ba_odBoxOk 3
      ⟨1173, 1181, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_90 :
    m9t07q_02ba_odBoxOk 3
      ⟨1181, 1189, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_91 :
    m9t07q_02ba_odBoxOk 3
      ⟨1189, 1197, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_92 :
    m9t07q_02ba_odBoxOk 3
      ⟨1197, 1205, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_93 :
    m9t07q_02ba_odBoxOk 3
      ⟨1205, 1213, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_94 :
    m9t07q_02ba_odBoxOk 3
      ⟨1213, 1217, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_95 :
    m9t07q_02ba_odBoxOk 3
      ⟨1217, 1221, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_96 :
    m9t07q_02ba_odBoxOk 3
      ⟨1221, 1225, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_97 :
    m9t07q_02ba_odBoxOk 3
      ⟨1225, 1229, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_98 :
    m9t07q_02ba_odBoxOk 3
      ⟨1229, 1233, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_99 :
    m9t07q_02ba_odBoxOk 3
      ⟨1233, 1237, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_100 :
    m9t07q_02ba_odBoxOk 3
      ⟨1237, 1241, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_101 :
    m9t07q_02ba_odBoxOk 3
      ⟨1241, 1245, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_102 :
    m9t07q_02ba_odBoxOk 3
      ⟨1245, 1249, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_103 :
    m9t07q_02ba_odBoxOk 3
      ⟨1249, 1253, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_104 :
    m9t07q_02ba_odBoxOk 3
      ⟨1253, 1257, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_105 :
    m9t07q_02ba_odBoxOk 3
      ⟨1257, 1261, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_106 :
    m9t07q_02ba_odBoxOk 3
      ⟨1261, 1265, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_107 :
    m9t07q_02ba_odBoxOk 3
      ⟨1265, 1269, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_108 :
    m9t07q_02ba_odBoxOk 3
      ⟨1269, 1273, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_109 :
    m9t07q_02ba_odBoxOk 3
      ⟨1273, 1277, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_110 :
    m9t07q_02ba_odBoxOk 3
      ⟨1277, 1281, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_111 :
    m9t07q_02ba_odBoxOk 3
      ⟨1281, 1285, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_112 :
    m9t07q_02ba_odBoxOk 3
      ⟨1285, 1293, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_113 :
    m9t07q_02ba_odBoxOk 3
      ⟨1293, 1301, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_114 :
    m9t07q_02ba_odBoxOk 3
      ⟨1301, 1309, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_115 :
    m9t07q_02ba_odBoxOk 3
      ⟨1309, 1317, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_116 :
    m9t07q_02ba_odBoxOk 3
      ⟨1317, 1325, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_117 :
    m9t07q_02ba_odBoxOk 3
      ⟨1325, 1333, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_118 :
    m9t07q_02ba_odBoxOk 3
      ⟨1333, 1341, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_119 :
    m9t07q_02ba_odBoxOk 3
      ⟨1341, 1349, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_120 :
    m9t07q_02ba_odBoxOk 3
      ⟨1349, 1357, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_121 :
    m9t07q_02ba_odBoxOk 3
      ⟨1357, 1373, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_122 :
    m9t07q_02ba_odBoxOk 3
      ⟨1373, 1389, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_123 :
    m9t07q_02ba_odBoxOk 3
      ⟨1389, 1405, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_124 :
    m9t07q_02ba_odBoxOk 3
      ⟨1405, 1421, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_125 :
    m9t07q_02ba_odBoxOk 3
      ⟨1421, 1437, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_126 :
    m9t07q_02ba_odBoxOk 3
      ⟨1437, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_127 :
    m9t07q_02ba_odBoxOk 3
      ⟨1453, 1469, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_128 :
    m9t07q_02ba_odBoxOk 3
      ⟨1469, 1485, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_129 :
    m9t07q_02ba_odBoxOk 3
      ⟨1485, 1501, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_130 :
    m9t07q_02ba_odBoxOk 3
      ⟨1501, 1517, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_131 :
    m9t07q_02ba_odBoxOk 3
      ⟨1517, 1533, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_132 :
    m9t07q_02ba_odBoxOk 3
      ⟨1533, 1565, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_133 :
    m9t07q_02ba_odBoxOk 3
      ⟨1565, 1597, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_134 :
    m9t07q_02ba_odBoxOk 3
      ⟨1597, 1629, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_135 :
    m9t07q_02ba_odBoxOk 3
      ⟨1629, 1661, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_136 :
    m9t07q_02ba_odBoxOk 3
      ⟨1661, 1693, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_137 :
    m9t07q_02ba_odBoxOk 3
      ⟨1693, 1725, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_138 :
    m9t07q_02ba_odBoxOk 3
      ⟨1725, 1757, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_139 :
    m9t07q_02ba_odBoxOk 3
      ⟨1757, 1789, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_140 :
    m9t07q_02ba_odBoxOk 3
      ⟨1789, 1821, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_141 :
    m9t07q_02ba_odBoxOk 3
      ⟨1821, 1853, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_142 :
    m9t07q_02ba_odBoxOk 3
      ⟨1853, 1885, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_143 :
    m9t07q_02ba_odBoxOk 3
      ⟨1885, 1917, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_144 :
    m9t07q_02ba_odBoxOk 3
      ⟨1917, 1981, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_145 :
    m9t07q_02ba_odBoxOk 3
      ⟨1981, 2045, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_146 :
    m9t07q_02ba_odBoxOk 3
      ⟨2045, 2109, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_147 :
    m9t07q_02ba_odBoxOk 3
      ⟨2109, 2173, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_148 :
    m9t07q_02ba_odBoxOk 3
      ⟨2173, 2237, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_149 :
    m9t07q_02ba_odBoxOk 3
      ⟨2237, 2301, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_150 :
    m9t07q_02ba_odBoxOk 3
      ⟨2301, 2365, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_151 :
    m9t07q_02ba_odBoxOk 3
      ⟨2365, 2429, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_152 :
    m9t07q_02ba_odBoxOk 3
      ⟨2429, 2493, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_153 :
    m9t07q_02ba_odBoxOk 3
      ⟨2493, 2557, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_154 :
    m9t07q_02ba_odBoxOk 3
      ⟨2557, 2621, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_155 :
    m9t07q_02ba_odBoxOk 3
      ⟨2621, 2685, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_156 :
    m9t07q_02ba_odBoxOk 3
      ⟨2685, 2749, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_157 :
    m9t07q_02ba_odBoxOk 3
      ⟨2749, 2877, 128, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_158 :
    m9t07q_02ba_odBoxOk 3
      ⟨2877, 3005, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_159 :
    m9t07q_02ba_odBoxOk 3
      ⟨3005, 3133, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_160 :
    m9t07q_02ba_odBoxOk 3
      ⟨3133, 3261, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_161 :
    m9t07q_02ba_odBoxOk 3
      ⟨3261, 3389, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_162 :
    m9t07q_02ba_odBoxOk 3
      ⟨3389, 3517, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_163 :
    m9t07q_02ba_odBoxOk 3
      ⟨3517, 3645, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_164 :
    m9t07q_02ba_odBoxOk 3
      ⟨3645, 3773, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_165 :
    m9t07q_02ba_odBoxOk 3
      ⟨3773, 3901, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_166 :
    m9t07q_02ba_odBoxOk 3
      ⟨3901, 4029, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_167 :
    m9t07q_02ba_odBoxOk 3
      ⟨4029, 4157, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_168 :
    m9t07q_02ba_odBoxOk 3
      ⟨4157, 4285, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_169 :
    m9t07q_02ba_odBoxOk 3
      ⟨4285, 4413, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_170 :
    m9t07q_02ba_odBoxOk 3
      ⟨4413, 4541, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_171 :
    m9t07q_02ba_odBoxOk 3
      ⟨4541, 4669, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_172 :
    m9t07q_02ba_odBoxOk 3
      ⟨4669, 4925, 128, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_173 :
    m9t07q_02ba_odBoxOk 3
      ⟨4925, 5181, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_174 :
    m9t07q_02ba_odBoxOk 3
      ⟨5181, 5437, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_175 :
    m9t07q_02ba_odBoxOk 3
      ⟨5437, 5693, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_176 :
    m9t07q_02ba_odBoxOk 3
      ⟨11386, 11837, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_177 :
    m9t07q_02ba_odBoxOk 3
      ⟨11837, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 3
      48 1
      757 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 3
      48 1
      4 1 (m9t07q_02ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_59 <|
  hr
private theorem m9t07q_02ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 3
      48 1
      1349 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 3
      48 1
      757 128 (m9t07q_02ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_119 <|
  hr
private theorem m9t07q_02ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 3
      48 1
      1349 128 m9t07q_02ba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od3_177 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_02ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 3
      48 1
      4 1 m9t07q_02ba_od3_boxes = true :=
  m9t07q_02ba_od3_ok_s0 <|
  m9t07q_02ba_od3_ok_s1 <|
  m9t07q_02ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
