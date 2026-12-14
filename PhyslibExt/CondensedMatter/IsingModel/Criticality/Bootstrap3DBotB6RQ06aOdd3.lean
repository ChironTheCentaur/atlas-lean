/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ06aCore

/-!
# Mixed Odd Chunk 3 for `[0.51735,0.517525]x[1.396,1.3962]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6rq_06a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_06a_od3_0 :
    b6rq_06a_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_1 :
    b6rq_06a_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_2 :
    b6rq_06a_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_3 :
    b6rq_06a_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_4 :
    b6rq_06a_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_5 :
    b6rq_06a_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_6 :
    b6rq_06a_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_7 :
    b6rq_06a_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_8 :
    b6rq_06a_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_9 :
    b6rq_06a_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_10 :
    b6rq_06a_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_11 :
    b6rq_06a_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_12 :
    b6rq_06a_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_13 :
    b6rq_06a_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_14 :
    b6rq_06a_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_15 :
    b6rq_06a_odBoxOk 3
      ⟨143, 144, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_16 :
    b6rq_06a_odBoxOk 3
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_17 :
    b6rq_06a_odBoxOk 3
      ⟨578, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_18 :
    b6rq_06a_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_19 :
    b6rq_06a_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_20 :
    b6rq_06a_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_21 :
    b6rq_06a_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_22 :
    b6rq_06a_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_23 :
    b6rq_06a_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_24 :
    b6rq_06a_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_25 :
    b6rq_06a_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_26 :
    b6rq_06a_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_27 :
    b6rq_06a_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_28 :
    b6rq_06a_odBoxOk 3
      ⟨589, 590, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_29 :
    b6rq_06a_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_30 :
    b6rq_06a_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_31 :
    b6rq_06a_odBoxOk 3
      ⟨1182, 1183, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_32 :
    b6rq_06a_odBoxOk 3
      ⟨1183, 1184, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_33 :
    b6rq_06a_odBoxOk 3
      ⟨1184, 1185, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_34 :
    b6rq_06a_odBoxOk 3
      ⟨1185, 1186, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_35 :
    b6rq_06a_odBoxOk 3
      ⟨1186, 1187, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_36 :
    b6rq_06a_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_37 :
    b6rq_06a_odBoxOk 3
      ⟨1188, 1189, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_38 :
    b6rq_06a_odBoxOk 3
      ⟨1189, 1190, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_39 :
    b6rq_06a_odBoxOk 3
      ⟨1190, 1191, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_40 :
    b6rq_06a_odBoxOk 3
      ⟨1191, 1192, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_41 :
    b6rq_06a_odBoxOk 3
      ⟨1192, 1193, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_42 :
    b6rq_06a_odBoxOk 3
      ⟨1193, 1194, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_43 :
    b6rq_06a_odBoxOk 3
      ⟨597, 598, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_44 :
    b6rq_06a_odBoxOk 3
      ⟨598, 599, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_45 :
    b6rq_06a_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_46 :
    b6rq_06a_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_47 :
    b6rq_06a_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_48 :
    b6rq_06a_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_49 :
    b6rq_06a_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_50 :
    b6rq_06a_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_51 :
    b6rq_06a_odBoxOk 3
      ⟨605, 607, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_52 :
    b6rq_06a_odBoxOk 3
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_53 :
    b6rq_06a_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_54 :
    b6rq_06a_odBoxOk 3
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_55 :
    b6rq_06a_odBoxOk 3
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_56 :
    b6rq_06a_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_57 :
    b6rq_06a_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_58 :
    b6rq_06a_odBoxOk 3
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_59 :
    b6rq_06a_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_60 :
    b6rq_06a_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_61 :
    b6rq_06a_odBoxOk 3
      ⟨625, 629, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_62 :
    b6rq_06a_odBoxOk 3
      ⟨629, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_63 :
    b6rq_06a_odBoxOk 3
      ⟨633, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_64 :
    b6rq_06a_odBoxOk 3
      ⟨637, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_65 :
    b6rq_06a_odBoxOk 3
      ⟨641, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_66 :
    b6rq_06a_odBoxOk 3
      ⟨645, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_67 :
    b6rq_06a_odBoxOk 3
      ⟨649, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_68 :
    b6rq_06a_odBoxOk 3
      ⟨653, 657, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_69 :
    b6rq_06a_odBoxOk 3
      ⟨657, 661, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_70 :
    b6rq_06a_odBoxOk 3
      ⟨661, 665, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_71 :
    b6rq_06a_odBoxOk 3
      ⟨665, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_72 :
    b6rq_06a_odBoxOk 3
      ⟨669, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_73 :
    b6rq_06a_odBoxOk 3
      ⟨673, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_74 :
    b6rq_06a_odBoxOk 3
      ⟨677, 681, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_75 :
    b6rq_06a_odBoxOk 3
      ⟨681, 685, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_76 :
    b6rq_06a_odBoxOk 3
      ⟨685, 689, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_77 :
    b6rq_06a_odBoxOk 3
      ⟨689, 693, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_78 :
    b6rq_06a_odBoxOk 3
      ⟨693, 697, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_79 :
    b6rq_06a_odBoxOk 3
      ⟨697, 701, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_80 :
    b6rq_06a_odBoxOk 3
      ⟨701, 705, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_81 :
    b6rq_06a_odBoxOk 3
      ⟨705, 709, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_82 :
    b6rq_06a_odBoxOk 3
      ⟨709, 713, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_83 :
    b6rq_06a_odBoxOk 3
      ⟨713, 717, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_84 :
    b6rq_06a_odBoxOk 3
      ⟨717, 721, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_85 :
    b6rq_06a_odBoxOk 3
      ⟨721, 725, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_86 :
    b6rq_06a_odBoxOk 3
      ⟨725, 729, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_87 :
    b6rq_06a_odBoxOk 3
      ⟨729, 733, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_88 :
    b6rq_06a_odBoxOk 3
      ⟨733, 737, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_89 :
    b6rq_06a_odBoxOk 3
      ⟨737, 741, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_90 :
    b6rq_06a_odBoxOk 3
      ⟨741, 745, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_91 :
    b6rq_06a_odBoxOk 3
      ⟨745, 749, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_92 :
    b6rq_06a_odBoxOk 3
      ⟨749, 753, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_93 :
    b6rq_06a_odBoxOk 3
      ⟨753, 757, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_94 :
    b6rq_06a_odBoxOk 3
      ⟨757, 761, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_95 :
    b6rq_06a_odBoxOk 3
      ⟨761, 765, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_96 :
    b6rq_06a_odBoxOk 3
      ⟨765, 769, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_97 :
    b6rq_06a_odBoxOk 3
      ⟨769, 773, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_98 :
    b6rq_06a_odBoxOk 3
      ⟨773, 777, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_99 :
    b6rq_06a_odBoxOk 3
      ⟨777, 781, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_100 :
    b6rq_06a_odBoxOk 3
      ⟨781, 785, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_101 :
    b6rq_06a_odBoxOk 3
      ⟨785, 789, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_102 :
    b6rq_06a_odBoxOk 3
      ⟨789, 793, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_103 :
    b6rq_06a_odBoxOk 3
      ⟨793, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_104 :
    b6rq_06a_odBoxOk 3
      ⟨797, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_105 :
    b6rq_06a_odBoxOk 3
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_106 :
    b6rq_06a_odBoxOk 3
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_107 :
    b6rq_06a_odBoxOk 3
      ⟨809, 813, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_108 :
    b6rq_06a_odBoxOk 3
      ⟨813, 817, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_109 :
    b6rq_06a_odBoxOk 3
      ⟨817, 821, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_110 :
    b6rq_06a_odBoxOk 3
      ⟨821, 825, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_111 :
    b6rq_06a_odBoxOk 3
      ⟨825, 829, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_112 :
    b6rq_06a_odBoxOk 3
      ⟨829, 833, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_113 :
    b6rq_06a_odBoxOk 3
      ⟨833, 837, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_114 :
    b6rq_06a_odBoxOk 3
      ⟨837, 841, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_115 :
    b6rq_06a_odBoxOk 3
      ⟨841, 845, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_116 :
    b6rq_06a_odBoxOk 3
      ⟨845, 849, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_117 :
    b6rq_06a_odBoxOk 3
      ⟨849, 853, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_118 :
    b6rq_06a_odBoxOk 3
      ⟨853, 857, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_119 :
    b6rq_06a_odBoxOk 3
      ⟨857, 861, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_120 :
    b6rq_06a_odBoxOk 3
      ⟨861, 865, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_121 :
    b6rq_06a_odBoxOk 3
      ⟨865, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_122 :
    b6rq_06a_odBoxOk 3
      ⟨869, 873, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_123 :
    b6rq_06a_odBoxOk 3
      ⟨873, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_124 :
    b6rq_06a_odBoxOk 3
      ⟨877, 881, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_125 :
    b6rq_06a_odBoxOk 3
      ⟨881, 885, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_126 :
    b6rq_06a_odBoxOk 3
      ⟨885, 889, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_127 :
    b6rq_06a_odBoxOk 3
      ⟨889, 893, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_128 :
    b6rq_06a_odBoxOk 3
      ⟨893, 897, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_129 :
    b6rq_06a_odBoxOk 3
      ⟨897, 901, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_130 :
    b6rq_06a_odBoxOk 3
      ⟨901, 905, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_131 :
    b6rq_06a_odBoxOk 3
      ⟨905, 909, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_132 :
    b6rq_06a_odBoxOk 3
      ⟨909, 913, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_133 :
    b6rq_06a_odBoxOk 3
      ⟨913, 917, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_134 :
    b6rq_06a_odBoxOk 3
      ⟨917, 925, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_135 :
    b6rq_06a_odBoxOk 3
      ⟨925, 933, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_136 :
    b6rq_06a_odBoxOk 3
      ⟨933, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_137 :
    b6rq_06a_odBoxOk 3
      ⟨941, 949, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_138 :
    b6rq_06a_odBoxOk 3
      ⟨949, 957, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_139 :
    b6rq_06a_odBoxOk 3
      ⟨957, 965, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_140 :
    b6rq_06a_odBoxOk 3
      ⟨965, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_141 :
    b6rq_06a_odBoxOk 3
      ⟨973, 981, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_142 :
    b6rq_06a_odBoxOk 3
      ⟨981, 989, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_143 :
    b6rq_06a_odBoxOk 3
      ⟨989, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_144 :
    b6rq_06a_odBoxOk 3
      ⟨997, 1005, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_145 :
    b6rq_06a_odBoxOk 3
      ⟨1005, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_146 :
    b6rq_06a_odBoxOk 3
      ⟨1013, 1021, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_147 :
    b6rq_06a_odBoxOk 3
      ⟨1021, 1037, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_148 :
    b6rq_06a_odBoxOk 3
      ⟨1037, 1053, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_149 :
    b6rq_06a_odBoxOk 3
      ⟨1053, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_150 :
    b6rq_06a_odBoxOk 3
      ⟨1069, 1085, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_151 :
    b6rq_06a_odBoxOk 3
      ⟨1085, 1101, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_152 :
    b6rq_06a_odBoxOk 3
      ⟨1101, 1117, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_153 :
    b6rq_06a_odBoxOk 3
      ⟨1117, 1133, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_154 :
    b6rq_06a_odBoxOk 3
      ⟨1133, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_155 :
    b6rq_06a_odBoxOk 3
      ⟨1149, 1165, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_156 :
    b6rq_06a_odBoxOk 3
      ⟨1165, 1181, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_157 :
    b6rq_06a_odBoxOk 3
      ⟨1181, 1197, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_158 :
    b6rq_06a_odBoxOk 3
      ⟨1197, 1213, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_159 :
    b6rq_06a_odBoxOk 3
      ⟨1213, 1229, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_160 :
    b6rq_06a_odBoxOk 3
      ⟨1229, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_161 :
    b6rq_06a_odBoxOk 3
      ⟨1245, 1261, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_162 :
    b6rq_06a_odBoxOk 3
      ⟨1261, 1293, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_163 :
    b6rq_06a_odBoxOk 3
      ⟨1293, 1325, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_164 :
    b6rq_06a_odBoxOk 3
      ⟨1325, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_165 :
    b6rq_06a_odBoxOk 3
      ⟨1357, 1389, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_166 :
    b6rq_06a_odBoxOk 3
      ⟨1389, 1421, 128, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_167 :
    b6rq_06a_odBoxOk 3
      ⟨1421, 1453, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_168 :
    b6rq_06a_odBoxOk 3
      ⟨1453, 1485, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_169 :
    b6rq_06a_odBoxOk 3
      ⟨1485, 1517, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_170 :
    b6rq_06a_odBoxOk 3
      ⟨1517, 1549, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_171 :
    b6rq_06a_odBoxOk 3
      ⟨1549, 1581, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_172 :
    b6rq_06a_odBoxOk 3
      ⟨1581, 1613, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_173 :
    b6rq_06a_odBoxOk 3
      ⟨1613, 1645, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_174 :
    b6rq_06a_odBoxOk 3
      ⟨1645, 1677, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_175 :
    b6rq_06a_odBoxOk 3
      ⟨1677, 1709, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_176 :
    b6rq_06a_odBoxOk 3
      ⟨1709, 1741, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_177 :
    b6rq_06a_odBoxOk 3
      ⟨1741, 1805, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_178 :
    b6rq_06a_odBoxOk 3
      ⟨1805, 1869, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_179 :
    b6rq_06a_odBoxOk 3
      ⟨1869, 1933, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_180 :
    b6rq_06a_odBoxOk 3
      ⟨1933, 1997, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_181 :
    b6rq_06a_odBoxOk 3
      ⟨1997, 2061, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_182 :
    b6rq_06a_odBoxOk 3
      ⟨2061, 2125, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_183 :
    b6rq_06a_odBoxOk 3
      ⟨2125, 2189, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_184 :
    b6rq_06a_odBoxOk 3
      ⟨2189, 2253, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_185 :
    b6rq_06a_odBoxOk 3
      ⟨2253, 2317, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_186 :
    b6rq_06a_odBoxOk 3
      ⟨2317, 2381, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_187 :
    b6rq_06a_odBoxOk 3
      ⟨2381, 2445, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_188 :
    b6rq_06a_odBoxOk 3
      ⟨2445, 2509, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_189 :
    b6rq_06a_odBoxOk 3
      ⟨2509, 2573, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_190 :
    b6rq_06a_odBoxOk 3
      ⟨2573, 2637, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_191 :
    b6rq_06a_odBoxOk 3
      ⟨2637, 2765, 128, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_192 :
    b6rq_06a_odBoxOk 3
      ⟨2765, 2893, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_193 :
    b6rq_06a_odBoxOk 3
      ⟨2893, 3021, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_194 :
    b6rq_06a_odBoxOk 3
      ⟨3021, 3149, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_195 :
    b6rq_06a_odBoxOk 3
      ⟨3149, 3277, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_196 :
    b6rq_06a_odBoxOk 3
      ⟨3277, 3405, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_197 :
    b6rq_06a_odBoxOk 3
      ⟨3405, 3533, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_198 :
    b6rq_06a_odBoxOk 3
      ⟨3533, 3661, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_199 :
    b6rq_06a_odBoxOk 3
      ⟨3661, 3789, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_200 :
    b6rq_06a_odBoxOk 3
      ⟨3789, 3917, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_201 :
    b6rq_06a_odBoxOk 3
      ⟨3917, 4045, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_202 :
    b6rq_06a_odBoxOk 3
      ⟨4045, 4173, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_203 :
    b6rq_06a_odBoxOk 3
      ⟨4173, 4301, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_204 :
    b6rq_06a_odBoxOk 3
      ⟨4301, 4429, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_205 :
    b6rq_06a_odBoxOk 3
      ⟨4429, 4557, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_206 :
    b6rq_06a_odBoxOk 3
      ⟨4557, 4813, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_207 :
    b6rq_06a_odBoxOk 3
      ⟨4813, 5069, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_208 :
    b6rq_06a_odBoxOk 3
      ⟨5069, 5325, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_209 :
    b6rq_06a_odBoxOk 3
      ⟨5325, 5581, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_210 :
    b6rq_06a_odBoxOk 3
      ⟨5581, 5837, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_211 :
    b6rq_06a_odBoxOk 3
      ⟨5837, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 3
      48 1
      623 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 3
      48 1
      4 1 (b6rq_06a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_59 <|
  hr
private theorem b6rq_06a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 3
      48 1
      861 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 3
      48 1
      623 128 (b6rq_06a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_119 <|
  hr
private theorem b6rq_06a_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 3
      48 1
      1933 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 3
      48 1
      861 128 (b6rq_06a_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_179 <|
  hr
private theorem b6rq_06a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 3
      48 1
      1933 128 b6rq_06a_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od3_211 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_06a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 3
      48 1
      4 1 b6rq_06a_od3_boxes = true :=
  b6rq_06a_od3_ok_s0 <|
  b6rq_06a_od3_ok_s1 <|
  b6rq_06a_od3_ok_s2 <|
  b6rq_06a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
