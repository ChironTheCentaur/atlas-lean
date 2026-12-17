/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.517]x[1.280625,1.28125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m8b_16aabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16aabb_od3_0 :
    m8b_16aabb_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_1 :
    m8b_16aabb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_2 :
    m8b_16aabb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_3 :
    m8b_16aabb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_4 :
    m8b_16aabb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_5 :
    m8b_16aabb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_6 :
    m8b_16aabb_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_7 :
    m8b_16aabb_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_8 :
    m8b_16aabb_odBoxOk 3
      ⟨136, 137, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_9 :
    m8b_16aabb_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_10 :
    m8b_16aabb_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_11 :
    m8b_16aabb_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_12 :
    m8b_16aabb_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_13 :
    m8b_16aabb_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_14 :
    m8b_16aabb_odBoxOk 3
      ⟨279, 280, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_15 :
    m8b_16aabb_odBoxOk 3
      ⟨280, 281, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_16 :
    m8b_16aabb_odBoxOk 3
      ⟨562, 563, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_17 :
    m8b_16aabb_odBoxOk 3
      ⟨563, 564, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_18 :
    m8b_16aabb_odBoxOk 3
      ⟨564, 565, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_19 :
    m8b_16aabb_odBoxOk 3
      ⟨565, 566, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_20 :
    m8b_16aabb_odBoxOk 3
      ⟨566, 567, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_21 :
    m8b_16aabb_odBoxOk 3
      ⟨567, 568, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_22 :
    m8b_16aabb_odBoxOk 3
      ⟨568, 569, 128, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_23 :
    m8b_16aabb_odBoxOk 3
      ⟨569, 570, 128, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_24 :
    m8b_16aabb_odBoxOk 3
      ⟨570, 571, 128, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_25 :
    m8b_16aabb_odBoxOk 3
      ⟨571, 572, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_26 :
    m8b_16aabb_odBoxOk 3
      ⟨572, 573, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_27 :
    m8b_16aabb_odBoxOk 3
      ⟨573, 574, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_28 :
    m8b_16aabb_odBoxOk 3
      ⟨574, 575, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_29 :
    m8b_16aabb_odBoxOk 3
      ⟨575, 576, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_30 :
    m8b_16aabb_odBoxOk 3
      ⟨576, 577, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_31 :
    m8b_16aabb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_32 :
    m8b_16aabb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_33 :
    m8b_16aabb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_34 :
    m8b_16aabb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_35 :
    m8b_16aabb_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_36 :
    m8b_16aabb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_37 :
    m8b_16aabb_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_38 :
    m8b_16aabb_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_39 :
    m8b_16aabb_odBoxOk 3
      ⟨585, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_40 :
    m8b_16aabb_odBoxOk 3
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_41 :
    m8b_16aabb_odBoxOk 3
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_42 :
    m8b_16aabb_odBoxOk 3
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_43 :
    m8b_16aabb_odBoxOk 3
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_44 :
    m8b_16aabb_odBoxOk 3
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_45 :
    m8b_16aabb_odBoxOk 3
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_46 :
    m8b_16aabb_odBoxOk 3
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_47 :
    m8b_16aabb_odBoxOk 3
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_48 :
    m8b_16aabb_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_49 :
    m8b_16aabb_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_50 :
    m8b_16aabb_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_51 :
    m8b_16aabb_odBoxOk 3
      ⟨609, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_52 :
    m8b_16aabb_odBoxOk 3
      ⟨613, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_53 :
    m8b_16aabb_odBoxOk 3
      ⟨617, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_54 :
    m8b_16aabb_odBoxOk 3
      ⟨621, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_55 :
    m8b_16aabb_odBoxOk 3
      ⟨625, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_56 :
    m8b_16aabb_odBoxOk 3
      ⟨629, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_57 :
    m8b_16aabb_odBoxOk 3
      ⟨633, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_58 :
    m8b_16aabb_odBoxOk 3
      ⟨637, 641, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_59 :
    m8b_16aabb_odBoxOk 3
      ⟨641, 645, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_60 :
    m8b_16aabb_odBoxOk 3
      ⟨645, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_61 :
    m8b_16aabb_odBoxOk 3
      ⟨649, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_62 :
    m8b_16aabb_odBoxOk 3
      ⟨653, 657, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_63 :
    m8b_16aabb_odBoxOk 3
      ⟨657, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_64 :
    m8b_16aabb_odBoxOk 3
      ⟨661, 665, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_65 :
    m8b_16aabb_odBoxOk 3
      ⟨665, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_66 :
    m8b_16aabb_odBoxOk 3
      ⟨669, 673, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_67 :
    m8b_16aabb_odBoxOk 3
      ⟨673, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_68 :
    m8b_16aabb_odBoxOk 3
      ⟨677, 681, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_69 :
    m8b_16aabb_odBoxOk 3
      ⟨681, 689, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_70 :
    m8b_16aabb_odBoxOk 3
      ⟨689, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_71 :
    m8b_16aabb_odBoxOk 3
      ⟨697, 705, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_72 :
    m8b_16aabb_odBoxOk 3
      ⟨705, 713, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_73 :
    m8b_16aabb_odBoxOk 3
      ⟨713, 721, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_74 :
    m8b_16aabb_odBoxOk 3
      ⟨721, 729, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_75 :
    m8b_16aabb_odBoxOk 3
      ⟨729, 737, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_76 :
    m8b_16aabb_odBoxOk 3
      ⟨737, 745, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_77 :
    m8b_16aabb_odBoxOk 3
      ⟨745, 753, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_78 :
    m8b_16aabb_odBoxOk 3
      ⟨753, 761, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_79 :
    m8b_16aabb_odBoxOk 3
      ⟨761, 769, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_80 :
    m8b_16aabb_odBoxOk 3
      ⟨769, 777, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_81 :
    m8b_16aabb_odBoxOk 3
      ⟨777, 785, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_82 :
    m8b_16aabb_odBoxOk 3
      ⟨785, 793, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_83 :
    m8b_16aabb_odBoxOk 3
      ⟨793, 801, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_84 :
    m8b_16aabb_odBoxOk 3
      ⟨801, 809, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_85 :
    m8b_16aabb_odBoxOk 3
      ⟨809, 825, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_86 :
    m8b_16aabb_odBoxOk 3
      ⟨825, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_87 :
    m8b_16aabb_odBoxOk 3
      ⟨841, 857, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_88 :
    m8b_16aabb_odBoxOk 3
      ⟨857, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_89 :
    m8b_16aabb_odBoxOk 3
      ⟨873, 889, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_90 :
    m8b_16aabb_odBoxOk 3
      ⟨889, 905, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_91 :
    m8b_16aabb_odBoxOk 3
      ⟨905, 921, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_92 :
    m8b_16aabb_odBoxOk 3
      ⟨921, 937, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_93 :
    m8b_16aabb_odBoxOk 3
      ⟨937, 953, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_94 :
    m8b_16aabb_odBoxOk 3
      ⟨953, 969, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_95 :
    m8b_16aabb_odBoxOk 3
      ⟨969, 985, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_96 :
    m8b_16aabb_odBoxOk 3
      ⟨985, 1001, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_97 :
    m8b_16aabb_odBoxOk 3
      ⟨1001, 1017, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_98 :
    m8b_16aabb_odBoxOk 3
      ⟨1017, 1033, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_99 :
    m8b_16aabb_odBoxOk 3
      ⟨1033, 1049, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_100 :
    m8b_16aabb_odBoxOk 3
      ⟨1049, 1065, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_101 :
    m8b_16aabb_odBoxOk 3
      ⟨1065, 1081, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_102 :
    m8b_16aabb_odBoxOk 3
      ⟨1081, 1097, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_103 :
    m8b_16aabb_odBoxOk 3
      ⟨1097, 1113, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_104 :
    m8b_16aabb_odBoxOk 3
      ⟨1113, 1129, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_105 :
    m8b_16aabb_odBoxOk 3
      ⟨1129, 1145, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_106 :
    m8b_16aabb_odBoxOk 3
      ⟨1145, 1161, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_107 :
    m8b_16aabb_odBoxOk 3
      ⟨1161, 1193, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_108 :
    m8b_16aabb_odBoxOk 3
      ⟨1193, 1225, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_109 :
    m8b_16aabb_odBoxOk 3
      ⟨1225, 1257, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_110 :
    m8b_16aabb_odBoxOk 3
      ⟨1257, 1289, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_111 :
    m8b_16aabb_odBoxOk 3
      ⟨1289, 1321, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_112 :
    m8b_16aabb_odBoxOk 3
      ⟨1321, 1353, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_113 :
    m8b_16aabb_odBoxOk 3
      ⟨1353, 1385, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_114 :
    m8b_16aabb_odBoxOk 3
      ⟨1385, 1417, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_115 :
    m8b_16aabb_odBoxOk 3
      ⟨1417, 1449, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_116 :
    m8b_16aabb_odBoxOk 3
      ⟨1449, 1481, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_117 :
    m8b_16aabb_odBoxOk 3
      ⟨1481, 1513, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_118 :
    m8b_16aabb_odBoxOk 3
      ⟨1513, 1545, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_119 :
    m8b_16aabb_odBoxOk 3
      ⟨1545, 1577, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_120 :
    m8b_16aabb_odBoxOk 3
      ⟨1577, 1609, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_121 :
    m8b_16aabb_odBoxOk 3
      ⟨1609, 1641, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_122 :
    m8b_16aabb_odBoxOk 3
      ⟨1641, 1673, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_123 :
    m8b_16aabb_odBoxOk 3
      ⟨1673, 1737, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_124 :
    m8b_16aabb_odBoxOk 3
      ⟨1737, 1801, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_125 :
    m8b_16aabb_odBoxOk 3
      ⟨1801, 1865, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_126 :
    m8b_16aabb_odBoxOk 3
      ⟨1865, 1929, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_127 :
    m8b_16aabb_odBoxOk 3
      ⟨1929, 1993, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_128 :
    m8b_16aabb_odBoxOk 3
      ⟨1993, 2057, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_129 :
    m8b_16aabb_odBoxOk 3
      ⟨2057, 2121, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_130 :
    m8b_16aabb_odBoxOk 3
      ⟨2121, 2185, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_131 :
    m8b_16aabb_odBoxOk 3
      ⟨2185, 2249, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_132 :
    m8b_16aabb_odBoxOk 3
      ⟨2249, 2313, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_133 :
    m8b_16aabb_odBoxOk 3
      ⟨2313, 2377, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_134 :
    m8b_16aabb_odBoxOk 3
      ⟨2377, 2505, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_135 :
    m8b_16aabb_odBoxOk 3
      ⟨2505, 2633, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_136 :
    m8b_16aabb_odBoxOk 3
      ⟨2633, 2761, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_137 :
    m8b_16aabb_odBoxOk 3
      ⟨2761, 2889, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_138 :
    m8b_16aabb_odBoxOk 3
      ⟨2889, 3017, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_139 :
    m8b_16aabb_odBoxOk 3
      ⟨3017, 3145, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_140 :
    m8b_16aabb_odBoxOk 3
      ⟨3145, 3273, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_141 :
    m8b_16aabb_odBoxOk 3
      ⟨3273, 3401, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_142 :
    m8b_16aabb_odBoxOk 3
      ⟨3401, 3529, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_143 :
    m8b_16aabb_odBoxOk 3
      ⟨3529, 3657, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_144 :
    m8b_16aabb_odBoxOk 3
      ⟨3657, 3913, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_145 :
    m8b_16aabb_odBoxOk 3
      ⟨3913, 4169, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_146 :
    m8b_16aabb_odBoxOk 3
      ⟨4169, 4425, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_147 :
    m8b_16aabb_odBoxOk 3
      ⟨4425, 4681, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_148 :
    m8b_16aabb_odBoxOk 3
      ⟨4681, 4937, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_149 :
    m8b_16aabb_odBoxOk 3
      ⟨4937, 5193, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_150 :
    m8b_16aabb_odBoxOk 3
      ⟨5193, 5449, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_151 :
    m8b_16aabb_odBoxOk 3
      ⟨5449, 5705, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_152 :
    m8b_16aabb_odBoxOk 3
      ⟨5705, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 3
      48 1
      645 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 3
      48 1
      4 1 (m8b_16aabb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_59 <|
  hr
private theorem m8b_16aabb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 3
      48 1
      1577 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 3
      48 1
      645 128 (m8b_16aabb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_119 <|
  hr
private theorem m8b_16aabb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 3
      48 1
      1577 128 m8b_16aabb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od3_152 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16aabb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 3
      48 1
      4 1 m8b_16aabb_od3_boxes = true :=
  m8b_16aabb_od3_ok_s0 <|
  m8b_16aabb_od3_ok_s1 <|
  m8b_16aabb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
