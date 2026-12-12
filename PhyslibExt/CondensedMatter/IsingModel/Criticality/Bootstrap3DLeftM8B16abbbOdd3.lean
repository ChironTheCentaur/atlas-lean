/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16abbbCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.517]x[1.281875,1.2825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m8b_16abbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16abbb_od3_0 :
    m8b_16abbb_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_1 :
    m8b_16abbb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_2 :
    m8b_16abbb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_3 :
    m8b_16abbb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_4 :
    m8b_16abbb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_5 :
    m8b_16abbb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_6 :
    m8b_16abbb_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_7 :
    m8b_16abbb_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_8 :
    m8b_16abbb_odBoxOk 3
      ⟨136, 137, 32, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_9 :
    m8b_16abbb_odBoxOk 3
      ⟨274, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_10 :
    m8b_16abbb_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_11 :
    m8b_16abbb_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_12 :
    m8b_16abbb_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_13 :
    m8b_16abbb_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_14 :
    m8b_16abbb_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_15 :
    m8b_16abbb_odBoxOk 3
      ⟨280, 281, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_16 :
    m8b_16abbb_odBoxOk 3
      ⟨281, 282, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_17 :
    m8b_16abbb_odBoxOk 3
      ⟨564, 565, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_18 :
    m8b_16abbb_odBoxOk 3
      ⟨565, 566, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_19 :
    m8b_16abbb_odBoxOk 3
      ⟨566, 567, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_20 :
    m8b_16abbb_odBoxOk 3
      ⟨567, 568, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_21 :
    m8b_16abbb_odBoxOk 3
      ⟨568, 569, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_22 :
    m8b_16abbb_odBoxOk 3
      ⟨569, 570, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_23 :
    m8b_16abbb_odBoxOk 3
      ⟨570, 571, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_24 :
    m8b_16abbb_odBoxOk 3
      ⟨571, 572, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_25 :
    m8b_16abbb_odBoxOk 3
      ⟨572, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_26 :
    m8b_16abbb_odBoxOk 3
      ⟨573, 574, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_27 :
    m8b_16abbb_odBoxOk 3
      ⟨574, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_28 :
    m8b_16abbb_odBoxOk 3
      ⟨575, 576, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_29 :
    m8b_16abbb_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_30 :
    m8b_16abbb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_31 :
    m8b_16abbb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_32 :
    m8b_16abbb_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_33 :
    m8b_16abbb_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_34 :
    m8b_16abbb_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_35 :
    m8b_16abbb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_36 :
    m8b_16abbb_odBoxOk 3
      ⟨583, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_37 :
    m8b_16abbb_odBoxOk 3
      ⟨585, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_38 :
    m8b_16abbb_odBoxOk 3
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_39 :
    m8b_16abbb_odBoxOk 3
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_40 :
    m8b_16abbb_odBoxOk 3
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_41 :
    m8b_16abbb_odBoxOk 3
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_42 :
    m8b_16abbb_odBoxOk 3
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_43 :
    m8b_16abbb_odBoxOk 3
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_44 :
    m8b_16abbb_odBoxOk 3
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_45 :
    m8b_16abbb_odBoxOk 3
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_46 :
    m8b_16abbb_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_47 :
    m8b_16abbb_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_48 :
    m8b_16abbb_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_49 :
    m8b_16abbb_odBoxOk 3
      ⟨609, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_50 :
    m8b_16abbb_odBoxOk 3
      ⟨613, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_51 :
    m8b_16abbb_odBoxOk 3
      ⟨617, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_52 :
    m8b_16abbb_odBoxOk 3
      ⟨621, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_53 :
    m8b_16abbb_odBoxOk 3
      ⟨625, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_54 :
    m8b_16abbb_odBoxOk 3
      ⟨629, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_55 :
    m8b_16abbb_odBoxOk 3
      ⟨633, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_56 :
    m8b_16abbb_odBoxOk 3
      ⟨637, 641, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_57 :
    m8b_16abbb_odBoxOk 3
      ⟨641, 645, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_58 :
    m8b_16abbb_odBoxOk 3
      ⟨645, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_59 :
    m8b_16abbb_odBoxOk 3
      ⟨649, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_60 :
    m8b_16abbb_odBoxOk 3
      ⟨653, 657, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_61 :
    m8b_16abbb_odBoxOk 3
      ⟨657, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_62 :
    m8b_16abbb_odBoxOk 3
      ⟨661, 665, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_63 :
    m8b_16abbb_odBoxOk 3
      ⟨665, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_64 :
    m8b_16abbb_odBoxOk 3
      ⟨669, 673, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_65 :
    m8b_16abbb_odBoxOk 3
      ⟨673, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_66 :
    m8b_16abbb_odBoxOk 3
      ⟨677, 681, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_67 :
    m8b_16abbb_odBoxOk 3
      ⟨681, 689, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_68 :
    m8b_16abbb_odBoxOk 3
      ⟨689, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_69 :
    m8b_16abbb_odBoxOk 3
      ⟨697, 705, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_70 :
    m8b_16abbb_odBoxOk 3
      ⟨705, 713, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_71 :
    m8b_16abbb_odBoxOk 3
      ⟨713, 721, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_72 :
    m8b_16abbb_odBoxOk 3
      ⟨721, 729, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_73 :
    m8b_16abbb_odBoxOk 3
      ⟨729, 737, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_74 :
    m8b_16abbb_odBoxOk 3
      ⟨737, 745, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_75 :
    m8b_16abbb_odBoxOk 3
      ⟨745, 753, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_76 :
    m8b_16abbb_odBoxOk 3
      ⟨753, 761, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_77 :
    m8b_16abbb_odBoxOk 3
      ⟨761, 769, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_78 :
    m8b_16abbb_odBoxOk 3
      ⟨769, 777, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_79 :
    m8b_16abbb_odBoxOk 3
      ⟨777, 785, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_80 :
    m8b_16abbb_odBoxOk 3
      ⟨785, 793, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_81 :
    m8b_16abbb_odBoxOk 3
      ⟨793, 801, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_82 :
    m8b_16abbb_odBoxOk 3
      ⟨801, 809, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_83 :
    m8b_16abbb_odBoxOk 3
      ⟨809, 817, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_84 :
    m8b_16abbb_odBoxOk 3
      ⟨817, 833, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_85 :
    m8b_16abbb_odBoxOk 3
      ⟨833, 849, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_86 :
    m8b_16abbb_odBoxOk 3
      ⟨849, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_87 :
    m8b_16abbb_odBoxOk 3
      ⟨865, 881, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_88 :
    m8b_16abbb_odBoxOk 3
      ⟨881, 897, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_89 :
    m8b_16abbb_odBoxOk 3
      ⟨897, 913, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_90 :
    m8b_16abbb_odBoxOk 3
      ⟨913, 929, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_91 :
    m8b_16abbb_odBoxOk 3
      ⟨929, 945, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_92 :
    m8b_16abbb_odBoxOk 3
      ⟨945, 961, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_93 :
    m8b_16abbb_odBoxOk 3
      ⟨961, 977, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_94 :
    m8b_16abbb_odBoxOk 3
      ⟨977, 993, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_95 :
    m8b_16abbb_odBoxOk 3
      ⟨993, 1009, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_96 :
    m8b_16abbb_odBoxOk 3
      ⟨1009, 1025, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_97 :
    m8b_16abbb_odBoxOk 3
      ⟨1025, 1041, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_98 :
    m8b_16abbb_odBoxOk 3
      ⟨1041, 1057, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_99 :
    m8b_16abbb_odBoxOk 3
      ⟨1057, 1073, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_100 :
    m8b_16abbb_odBoxOk 3
      ⟨1073, 1089, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_101 :
    m8b_16abbb_odBoxOk 3
      ⟨1089, 1105, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_102 :
    m8b_16abbb_odBoxOk 3
      ⟨1105, 1121, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_103 :
    m8b_16abbb_odBoxOk 3
      ⟨1121, 1137, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_104 :
    m8b_16abbb_odBoxOk 3
      ⟨1137, 1153, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_105 :
    m8b_16abbb_odBoxOk 3
      ⟨1153, 1185, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_106 :
    m8b_16abbb_odBoxOk 3
      ⟨1185, 1217, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_107 :
    m8b_16abbb_odBoxOk 3
      ⟨1217, 1249, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_108 :
    m8b_16abbb_odBoxOk 3
      ⟨1249, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_109 :
    m8b_16abbb_odBoxOk 3
      ⟨1281, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_110 :
    m8b_16abbb_odBoxOk 3
      ⟨1313, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_111 :
    m8b_16abbb_odBoxOk 3
      ⟨1345, 1377, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_112 :
    m8b_16abbb_odBoxOk 3
      ⟨1377, 1409, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_113 :
    m8b_16abbb_odBoxOk 3
      ⟨1409, 1441, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_114 :
    m8b_16abbb_odBoxOk 3
      ⟨1441, 1473, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_115 :
    m8b_16abbb_odBoxOk 3
      ⟨1473, 1505, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_116 :
    m8b_16abbb_odBoxOk 3
      ⟨1505, 1537, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_117 :
    m8b_16abbb_odBoxOk 3
      ⟨1537, 1569, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_118 :
    m8b_16abbb_odBoxOk 3
      ⟨1569, 1601, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_119 :
    m8b_16abbb_odBoxOk 3
      ⟨1601, 1633, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_120 :
    m8b_16abbb_odBoxOk 3
      ⟨1633, 1665, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_121 :
    m8b_16abbb_odBoxOk 3
      ⟨1665, 1729, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_122 :
    m8b_16abbb_odBoxOk 3
      ⟨1729, 1793, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_123 :
    m8b_16abbb_odBoxOk 3
      ⟨1793, 1857, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_124 :
    m8b_16abbb_odBoxOk 3
      ⟨1857, 1921, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_125 :
    m8b_16abbb_odBoxOk 3
      ⟨1921, 1985, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_126 :
    m8b_16abbb_odBoxOk 3
      ⟨1985, 2049, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_127 :
    m8b_16abbb_odBoxOk 3
      ⟨2049, 2113, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_128 :
    m8b_16abbb_odBoxOk 3
      ⟨2113, 2177, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_129 :
    m8b_16abbb_odBoxOk 3
      ⟨2177, 2241, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_130 :
    m8b_16abbb_odBoxOk 3
      ⟨2241, 2305, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_131 :
    m8b_16abbb_odBoxOk 3
      ⟨2305, 2369, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_132 :
    m8b_16abbb_odBoxOk 3
      ⟨2369, 2497, 128, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_133 :
    m8b_16abbb_odBoxOk 3
      ⟨2497, 2625, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_134 :
    m8b_16abbb_odBoxOk 3
      ⟨2625, 2753, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_135 :
    m8b_16abbb_odBoxOk 3
      ⟨2753, 2881, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_136 :
    m8b_16abbb_odBoxOk 3
      ⟨2881, 3009, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_137 :
    m8b_16abbb_odBoxOk 3
      ⟨3009, 3137, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_138 :
    m8b_16abbb_odBoxOk 3
      ⟨3137, 3265, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_139 :
    m8b_16abbb_odBoxOk 3
      ⟨3265, 3393, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_140 :
    m8b_16abbb_odBoxOk 3
      ⟨3393, 3521, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_141 :
    m8b_16abbb_odBoxOk 3
      ⟨3521, 3649, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_142 :
    m8b_16abbb_odBoxOk 3
      ⟨3649, 3905, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_143 :
    m8b_16abbb_odBoxOk 3
      ⟨3905, 4161, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_144 :
    m8b_16abbb_odBoxOk 3
      ⟨4161, 4417, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_145 :
    m8b_16abbb_odBoxOk 3
      ⟨4417, 4673, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_146 :
    m8b_16abbb_odBoxOk 3
      ⟨4673, 4929, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_147 :
    m8b_16abbb_odBoxOk 3
      ⟨4929, 5185, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_148 :
    m8b_16abbb_odBoxOk 3
      ⟨5185, 5441, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_149 :
    m8b_16abbb_odBoxOk 3
      ⟨5441, 5697, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_150 :
    m8b_16abbb_odBoxOk 3
      ⟨5697, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16abbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abbb_pPos m8b_16abbb_pNeg m8b_16abbb_pPosCol m8b_16abbb_pNegCol
      4132 4136 10255 10260 8000 3
      48 1
      653 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abbb_pPos m8b_16abbb_pNeg m8b_16abbb_pPosCol m8b_16abbb_pNegCol
      4132 4136 10255 10260 8000 3
      48 1
      4 1 (m8b_16abbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_59 <|
  hr
private theorem m8b_16abbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abbb_pPos m8b_16abbb_pNeg m8b_16abbb_pPosCol m8b_16abbb_pNegCol
      4132 4136 10255 10260 8000 3
      48 1
      1633 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abbb_pPos m8b_16abbb_pNeg m8b_16abbb_pPosCol m8b_16abbb_pNegCol
      4132 4136 10255 10260 8000 3
      48 1
      653 128 (m8b_16abbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_119 <|
  hr
private theorem m8b_16abbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abbb_pPos m8b_16abbb_pNeg m8b_16abbb_pPosCol m8b_16abbb_pNegCol
      4132 4136 10255 10260 8000 3
      48 1
      1633 128 m8b_16abbb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16abbb_od3_150 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16abbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abbb_pPos m8b_16abbb_pNeg m8b_16abbb_pPosCol m8b_16abbb_pNegCol
      4132 4136 10255 10260 8000 3
      48 1
      4 1 m8b_16abbb_od3_boxes = true :=
  m8b_16abbb_od3_ok_s0 <|
  m8b_16abbb_od3_ok_s1 <|
  m8b_16abbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
