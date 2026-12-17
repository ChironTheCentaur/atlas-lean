/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbaCore

/-!
# Mixed Even Chunk 3 for `[0.518225,0.5184]x[1.397,1.39725]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r1_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03bba_ev6_0 :
    b6r1_03bba_evBoxOk 6 ⟨3584, 3585, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_1 :
    b6r1_03bba_evBoxOk 6 ⟨3585, 3587, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_2 :
    b6r1_03bba_evBoxOk 6 ⟨3587, 3589, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_3 :
    b6r1_03bba_evBoxOk 6 ⟨3589, 3591, 512, 25, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_4 :
    b6r1_03bba_evBoxOk 6 ⟨3591, 3592, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_5 :
    b6r1_03bba_evBoxOk 6 ⟨3592, 3593, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_6 :
    b6r1_03bba_evBoxOk 6 ⟨3593, 3594, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_7 :
    b6r1_03bba_evBoxOk 6 ⟨3594, 3595, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_8 :
    b6r1_03bba_evBoxOk 6 ⟨3595, 3596, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_9 :
    b6r1_03bba_evBoxOk 6 ⟨1798, 1799, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_10 :
    b6r1_03bba_evBoxOk 6 ⟨1799, 1800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_11 :
    b6r1_03bba_evBoxOk 6 ⟨1800, 1801, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_12 :
    b6r1_03bba_evBoxOk 6 ⟨1801, 1802, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_13 :
    b6r1_03bba_evBoxOk 6 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_14 :
    b6r1_03bba_evBoxOk 6 ⟨902, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_15 :
    b6r1_03bba_evBoxOk 6 ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_16 :
    b6r1_03bba_evBoxOk 6 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_17 :
    b6r1_03bba_evBoxOk 6 ⟨905, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_18 :
    b6r1_03bba_evBoxOk 6 ⟨907, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_19 :
    b6r1_03bba_evBoxOk 6 ⟨909, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_20 :
    b6r1_03bba_evBoxOk 6 ⟨911, 913, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_21 :
    b6r1_03bba_evBoxOk 6 ⟨913, 915, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_22 :
    b6r1_03bba_evBoxOk 6 ⟨915, 917, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_23 :
    b6r1_03bba_evBoxOk 6 ⟨917, 919, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_24 :
    b6r1_03bba_evBoxOk 6 ⟨919, 921, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_25 :
    b6r1_03bba_evBoxOk 6 ⟨921, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_26 :
    b6r1_03bba_evBoxOk 6 ⟨925, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_27 :
    b6r1_03bba_evBoxOk 6 ⟨929, 933, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_28 :
    b6r1_03bba_evBoxOk 6 ⟨933, 937, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_29 :
    b6r1_03bba_evBoxOk 6 ⟨937, 941, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_30 :
    b6r1_03bba_evBoxOk 6 ⟨941, 945, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_31 :
    b6r1_03bba_evBoxOk 6 ⟨945, 949, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_32 :
    b6r1_03bba_evBoxOk 6 ⟨949, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_33 :
    b6r1_03bba_evBoxOk 6 ⟨953, 957, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_34 :
    b6r1_03bba_evBoxOk 6 ⟨957, 961, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_35 :
    b6r1_03bba_evBoxOk 6 ⟨961, 965, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_36 :
    b6r1_03bba_evBoxOk 6 ⟨965, 969, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_37 :
    b6r1_03bba_evBoxOk 6 ⟨969, 973, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_38 :
    b6r1_03bba_evBoxOk 6 ⟨973, 977, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_39 :
    b6r1_03bba_evBoxOk 6 ⟨977, 981, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_40 :
    b6r1_03bba_evBoxOk 6 ⟨981, 985, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_41 :
    b6r1_03bba_evBoxOk 6 ⟨985, 989, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_42 :
    b6r1_03bba_evBoxOk 6 ⟨989, 993, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_43 :
    b6r1_03bba_evBoxOk 6 ⟨993, 997, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_44 :
    b6r1_03bba_evBoxOk 6 ⟨997, 1001, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_45 :
    b6r1_03bba_evBoxOk 6 ⟨1001, 1005, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_46 :
    b6r1_03bba_evBoxOk 6 ⟨1005, 1009, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_47 :
    b6r1_03bba_evBoxOk 6 ⟨1009, 1013, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_48 :
    b6r1_03bba_evBoxOk 6 ⟨1013, 1017, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_49 :
    b6r1_03bba_evBoxOk 6 ⟨1017, 1021, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_50 :
    b6r1_03bba_evBoxOk 6 ⟨1021, 1025, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_51 :
    b6r1_03bba_evBoxOk 6 ⟨1025, 1029, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_52 :
    b6r1_03bba_evBoxOk 6 ⟨1029, 1033, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_53 :
    b6r1_03bba_evBoxOk 6 ⟨1033, 1037, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_54 :
    b6r1_03bba_evBoxOk 6 ⟨1037, 1041, 128, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_55 :
    b6r1_03bba_evBoxOk 6 ⟨1041, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_56 :
    b6r1_03bba_evBoxOk 6 ⟨1043, 1045, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_57 :
    b6r1_03bba_evBoxOk 6 ⟨1045, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_58 :
    b6r1_03bba_evBoxOk 6 ⟨1047, 1049, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_59 :
    b6r1_03bba_evBoxOk 6 ⟨1049, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_60 :
    b6r1_03bba_evBoxOk 6 ⟨1051, 1053, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_61 :
    b6r1_03bba_evBoxOk 6 ⟨1053, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_62 :
    b6r1_03bba_evBoxOk 6 ⟨1055, 1057, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_63 :
    b6r1_03bba_evBoxOk 6 ⟨1057, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_64 :
    b6r1_03bba_evBoxOk 6 ⟨1059, 1061, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_65 :
    b6r1_03bba_evBoxOk 6 ⟨1061, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_66 :
    b6r1_03bba_evBoxOk 6 ⟨1063, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_67 :
    b6r1_03bba_evBoxOk 6 ⟨1065, 1067, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_68 :
    b6r1_03bba_evBoxOk 6 ⟨1067, 1069, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_69 :
    b6r1_03bba_evBoxOk 6 ⟨1069, 1071, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_70 :
    b6r1_03bba_evBoxOk 6 ⟨1071, 1073, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_71 :
    b6r1_03bba_evBoxOk 6 ⟨1073, 1075, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_72 :
    b6r1_03bba_evBoxOk 6 ⟨1075, 1077, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_73 :
    b6r1_03bba_evBoxOk 6 ⟨1077, 1078, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_74 :
    b6r1_03bba_evBoxOk 6 ⟨1078, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_75 :
    b6r1_03bba_evBoxOk 6 ⟨1079, 1080, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_76 :
    b6r1_03bba_evBoxOk 6 ⟨1080, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_77 :
    b6r1_03bba_evBoxOk 6 ⟨1081, 1082, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_78 :
    b6r1_03bba_evBoxOk 6 ⟨1082, 1083, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_79 :
    b6r1_03bba_evBoxOk 6 ⟨1083, 1084, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_80 :
    b6r1_03bba_evBoxOk 6 ⟨1084, 1085, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_81 :
    b6r1_03bba_evBoxOk 6 ⟨1085, 1086, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_82 :
    b6r1_03bba_evBoxOk 6 ⟨1086, 1087, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_83 :
    b6r1_03bba_evBoxOk 6 ⟨1087, 1088, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_84 :
    b6r1_03bba_evBoxOk 6 ⟨1088, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_85 :
    b6r1_03bba_evBoxOk 6 ⟨1089, 1090, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_86 :
    b6r1_03bba_evBoxOk 6 ⟨1090, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_87 :
    b6r1_03bba_evBoxOk 6 ⟨1091, 1092, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_88 :
    b6r1_03bba_evBoxOk 6 ⟨546, 547, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_89 :
    b6r1_03bba_evBoxOk 6 ⟨547, 548, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_90 :
    b6r1_03bba_evBoxOk 6 ⟨548, 549, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_91 :
    b6r1_03bba_evBoxOk 6 ⟨549, 550, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_92 :
    b6r1_03bba_evBoxOk 6 ⟨550, 551, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_93 :
    b6r1_03bba_evBoxOk 6 ⟨551, 552, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_94 :
    b6r1_03bba_evBoxOk 6 ⟨552, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_95 :
    b6r1_03bba_evBoxOk 6 ⟨553, 554, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_96 :
    b6r1_03bba_evBoxOk 6 ⟨554, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_97 :
    b6r1_03bba_evBoxOk 6 ⟨555, 556, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_98 :
    b6r1_03bba_evBoxOk 6 ⟨556, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_99 :
    b6r1_03bba_evBoxOk 6 ⟨557, 558, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_100 :
    b6r1_03bba_evBoxOk 6 ⟨558, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_101 :
    b6r1_03bba_evBoxOk 6 ⟨559, 560, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_102 :
    b6r1_03bba_evBoxOk 6 ⟨560, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_103 :
    b6r1_03bba_evBoxOk 6 ⟨561, 563, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_104 :
    b6r1_03bba_evBoxOk 6 ⟨563, 565, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_105 :
    b6r1_03bba_evBoxOk 6 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_106 :
    b6r1_03bba_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_107 :
    b6r1_03bba_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_108 :
    b6r1_03bba_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_109 :
    b6r1_03bba_evBoxOk 6 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_110 :
    b6r1_03bba_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_111 :
    b6r1_03bba_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_112 :
    b6r1_03bba_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_113 :
    b6r1_03bba_evBoxOk 6 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_114 :
    b6r1_03bba_evBoxOk 6 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_115 :
    b6r1_03bba_evBoxOk 6 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_116 :
    b6r1_03bba_evBoxOk 6 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_117 :
    b6r1_03bba_evBoxOk 6 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_118 :
    b6r1_03bba_evBoxOk 6 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_119 :
    b6r1_03bba_evBoxOk 6 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_120 :
    b6r1_03bba_evBoxOk 6 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_121 :
    b6r1_03bba_evBoxOk 6 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_122 :
    b6r1_03bba_evBoxOk 6 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_123 :
    b6r1_03bba_evBoxOk 6 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_124 :
    b6r1_03bba_evBoxOk 6 ⟨603, 605, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_125 :
    b6r1_03bba_evBoxOk 6 ⟨605, 607, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_126 :
    b6r1_03bba_evBoxOk 6 ⟨607, 609, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_127 :
    b6r1_03bba_evBoxOk 6 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_128 :
    b6r1_03bba_evBoxOk 6 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_129 :
    b6r1_03bba_evBoxOk 6 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_130 :
    b6r1_03bba_evBoxOk 6 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_131 :
    b6r1_03bba_evBoxOk 6 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_132 :
    b6r1_03bba_evBoxOk 6 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_133 :
    b6r1_03bba_evBoxOk 6 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_134 :
    b6r1_03bba_evBoxOk 6 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_135 :
    b6r1_03bba_evBoxOk 6 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_136 :
    b6r1_03bba_evBoxOk 6 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_137 :
    b6r1_03bba_evBoxOk 6 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_138 :
    b6r1_03bba_evBoxOk 6 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_139 :
    b6r1_03bba_evBoxOk 6 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_140 :
    b6r1_03bba_evBoxOk 6 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_141 :
    b6r1_03bba_evBoxOk 6 ⟨637, 639, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_142 :
    b6r1_03bba_evBoxOk 6 ⟨639, 641, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_143 :
    b6r1_03bba_evBoxOk 6 ⟨641, 642, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_144 :
    b6r1_03bba_evBoxOk 6 ⟨642, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_145 :
    b6r1_03bba_evBoxOk 6 ⟨643, 644, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_146 :
    b6r1_03bba_evBoxOk 6 ⟨644, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_147 :
    b6r1_03bba_evBoxOk 6 ⟨645, 646, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_148 :
    b6r1_03bba_evBoxOk 6 ⟨646, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_149 :
    b6r1_03bba_evBoxOk 6 ⟨647, 648, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_150 :
    b6r1_03bba_evBoxOk 6 ⟨648, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_151 :
    b6r1_03bba_evBoxOk 6 ⟨649, 650, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_152 :
    b6r1_03bba_evBoxOk 6 ⟨650, 651, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_153 :
    b6r1_03bba_evBoxOk 6 ⟨651, 652, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_154 :
    b6r1_03bba_evBoxOk 6 ⟨652, 653, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_155 :
    b6r1_03bba_evBoxOk 6 ⟨653, 654, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_156 :
    b6r1_03bba_evBoxOk 6 ⟨654, 655, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_157 :
    b6r1_03bba_evBoxOk 6 ⟨655, 656, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_158 :
    b6r1_03bba_evBoxOk 6 ⟨1312, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_159 :
    b6r1_03bba_evBoxOk 6 ⟨1313, 1314, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_160 :
    b6r1_03bba_evBoxOk 6 ⟨1314, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_161 :
    b6r1_03bba_evBoxOk 6 ⟨1315, 1316, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_162 :
    b6r1_03bba_evBoxOk 6 ⟨1316, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_163 :
    b6r1_03bba_evBoxOk 6 ⟨1317, 1318, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_164 :
    b6r1_03bba_evBoxOk 6 ⟨1318, 1319, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_165 :
    b6r1_03bba_evBoxOk 6 ⟨1319, 1320, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_166 :
    b6r1_03bba_evBoxOk 6 ⟨1320, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_167 :
    b6r1_03bba_evBoxOk 6 ⟨1321, 1322, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_168 :
    b6r1_03bba_evBoxOk 6 ⟨1322, 1323, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_169 :
    b6r1_03bba_evBoxOk 6 ⟨1323, 1324, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_170 :
    b6r1_03bba_evBoxOk 6 ⟨1324, 1325, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_171 :
    b6r1_03bba_evBoxOk 6 ⟨1325, 1326, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_172 :
    b6r1_03bba_evBoxOk 6 ⟨1326, 1327, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_173 :
    b6r1_03bba_evBoxOk 6 ⟨1327, 1328, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_174 :
    b6r1_03bba_evBoxOk 6 ⟨1328, 1329, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_175 :
    b6r1_03bba_evBoxOk 6 ⟨1329, 1330, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_176 :
    b6r1_03bba_evBoxOk 6 ⟨1330, 1331, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_177 :
    b6r1_03bba_evBoxOk 6 ⟨1331, 1332, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_178 :
    b6r1_03bba_evBoxOk 6 ⟨1332, 1333, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_179 :
    b6r1_03bba_evBoxOk 6 ⟨1333, 1334, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_180 :
    b6r1_03bba_evBoxOk 6 ⟨1334, 1335, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_181 :
    b6r1_03bba_evBoxOk 6 ⟨1335, 1336, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_182 :
    b6r1_03bba_evBoxOk 6 ⟨1336, 1337, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_183 :
    b6r1_03bba_evBoxOk 6 ⟨1337, 1338, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_184 :
    b6r1_03bba_evBoxOk 6 ⟨1338, 1339, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_185 :
    b6r1_03bba_evBoxOk 6 ⟨1339, 1341, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_186 :
    b6r1_03bba_evBoxOk 6 ⟨1341, 1343, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_187 :
    b6r1_03bba_evBoxOk 6 ⟨1343, 1345, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_188 :
    b6r1_03bba_evBoxOk 6 ⟨1345, 1347, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_189 :
    b6r1_03bba_evBoxOk 6 ⟨1347, 1349, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_190 :
    b6r1_03bba_evBoxOk 6 ⟨1349, 1351, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_191 :
    b6r1_03bba_evBoxOk 6 ⟨1351, 1353, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_192 :
    b6r1_03bba_evBoxOk 6 ⟨1353, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_193 :
    b6r1_03bba_evBoxOk 6 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_194 :
    b6r1_03bba_evBoxOk 6 ⟨1357, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_195 :
    b6r1_03bba_evBoxOk 6 ⟨1359, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_196 :
    b6r1_03bba_evBoxOk 6 ⟨1361, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_197 :
    b6r1_03bba_evBoxOk 6 ⟨1363, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_198 :
    b6r1_03bba_evBoxOk 6 ⟨1365, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_199 :
    b6r1_03bba_evBoxOk 6 ⟨1367, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_200 :
    b6r1_03bba_evBoxOk 6 ⟨1369, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_201 :
    b6r1_03bba_evBoxOk 6 ⟨1371, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_202 :
    b6r1_03bba_evBoxOk 6 ⟨1373, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_203 :
    b6r1_03bba_evBoxOk 6 ⟨1375, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_204 :
    b6r1_03bba_evBoxOk 6 ⟨1377, 1381, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_205 :
    b6r1_03bba_evBoxOk 6 ⟨1381, 1385, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_206 :
    b6r1_03bba_evBoxOk 6 ⟨1385, 1389, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_207 :
    b6r1_03bba_evBoxOk 6 ⟨1389, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_208 :
    b6r1_03bba_evBoxOk 6 ⟨1393, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_209 :
    b6r1_03bba_evBoxOk 6 ⟨1397, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_210 :
    b6r1_03bba_evBoxOk 6 ⟨1401, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_211 :
    b6r1_03bba_evBoxOk 6 ⟨1405, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_212 :
    b6r1_03bba_evBoxOk 6 ⟨1409, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_213 :
    b6r1_03bba_evBoxOk 6 ⟨1413, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_214 :
    b6r1_03bba_evBoxOk 6 ⟨1417, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_215 :
    b6r1_03bba_evBoxOk 6 ⟨1421, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_216 :
    b6r1_03bba_evBoxOk 6 ⟨1425, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_217 :
    b6r1_03bba_evBoxOk 6 ⟨1429, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_218 :
    b6r1_03bba_evBoxOk 6 ⟨1433, 1437, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_219 :
    b6r1_03bba_evBoxOk 6 ⟨1437, 1441, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_220 :
    b6r1_03bba_evBoxOk 6 ⟨1441, 1445, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_221 :
    b6r1_03bba_evBoxOk 6 ⟨1445, 1449, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_222 :
    b6r1_03bba_evBoxOk 6 ⟨1449, 1453, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_223 :
    b6r1_03bba_evBoxOk 6 ⟨1453, 1457, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_224 :
    b6r1_03bba_evBoxOk 6 ⟨1457, 1461, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_225 :
    b6r1_03bba_evBoxOk 6 ⟨1461, 1465, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_226 :
    b6r1_03bba_evBoxOk 6 ⟨1465, 1469, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_227 :
    b6r1_03bba_evBoxOk 6 ⟨1469, 1473, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_228 :
    b6r1_03bba_evBoxOk 6 ⟨1473, 1477, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_229 :
    b6r1_03bba_evBoxOk 6 ⟨1477, 1481, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_230 :
    b6r1_03bba_evBoxOk 6 ⟨1481, 1485, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_231 :
    b6r1_03bba_evBoxOk 6 ⟨1485, 1489, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_232 :
    b6r1_03bba_evBoxOk 6 ⟨1489, 1493, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_233 :
    b6r1_03bba_evBoxOk 6 ⟨1493, 1497, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_234 :
    b6r1_03bba_evBoxOk 6 ⟨1497, 1501, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_235 :
    b6r1_03bba_evBoxOk 6 ⟨1501, 1505, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_236 :
    b6r1_03bba_evBoxOk 6 ⟨1505, 1509, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_237 :
    b6r1_03bba_evBoxOk 6 ⟨1509, 1513, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_238 :
    b6r1_03bba_evBoxOk 6 ⟨1513, 1517, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_239 :
    b6r1_03bba_evBoxOk 6 ⟨1517, 1521, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_240 :
    b6r1_03bba_evBoxOk 6 ⟨1521, 1525, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_241 :
    b6r1_03bba_evBoxOk 6 ⟨1525, 1529, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_242 :
    b6r1_03bba_evBoxOk 6 ⟨1529, 1533, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_243 :
    b6r1_03bba_evBoxOk 6 ⟨1533, 1537, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_244 :
    b6r1_03bba_evBoxOk 6 ⟨1537, 1541, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_245 :
    b6r1_03bba_evBoxOk 6 ⟨1541, 1545, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_246 :
    b6r1_03bba_evBoxOk 6 ⟨1545, 1549, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_247 :
    b6r1_03bba_evBoxOk 6 ⟨1549, 1553, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_248 :
    b6r1_03bba_evBoxOk 6 ⟨1553, 1557, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_249 :
    b6r1_03bba_evBoxOk 6 ⟨1557, 1561, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_250 :
    b6r1_03bba_evBoxOk 6 ⟨1561, 1565, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_251 :
    b6r1_03bba_evBoxOk 6 ⟨1565, 1569, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_252 :
    b6r1_03bba_evBoxOk 6 ⟨1569, 1573, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_253 :
    b6r1_03bba_evBoxOk 6 ⟨1573, 1577, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_254 :
    b6r1_03bba_evBoxOk 6 ⟨1577, 1581, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_255 :
    b6r1_03bba_evBoxOk 6 ⟨1581, 1585, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_256 :
    b6r1_03bba_evBoxOk 6 ⟨1585, 1589, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_257 :
    b6r1_03bba_evBoxOk 6 ⟨1589, 1593, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_258 :
    b6r1_03bba_evBoxOk 6 ⟨1593, 1597, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_259 :
    b6r1_03bba_evBoxOk 6 ⟨1597, 1601, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_260 :
    b6r1_03bba_evBoxOk 6 ⟨1601, 1605, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_261 :
    b6r1_03bba_evBoxOk 6 ⟨1605, 1609, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_262 :
    b6r1_03bba_evBoxOk 6 ⟨1609, 1613, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_263 :
    b6r1_03bba_evBoxOk 6 ⟨1613, 1617, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_264 :
    b6r1_03bba_evBoxOk 6 ⟨1617, 1625, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_265 :
    b6r1_03bba_evBoxOk 6 ⟨1625, 1633, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_266 :
    b6r1_03bba_evBoxOk 6 ⟨1633, 1641, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_267 :
    b6r1_03bba_evBoxOk 6 ⟨1641, 1649, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_268 :
    b6r1_03bba_evBoxOk 6 ⟨1649, 1657, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_269 :
    b6r1_03bba_evBoxOk 6 ⟨1657, 1665, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_270 :
    b6r1_03bba_evBoxOk 6 ⟨1665, 1673, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_271 :
    b6r1_03bba_evBoxOk 6 ⟨1673, 1681, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_272 :
    b6r1_03bba_evBoxOk 6 ⟨1681, 1689, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_273 :
    b6r1_03bba_evBoxOk 6 ⟨1689, 1697, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_274 :
    b6r1_03bba_evBoxOk 6 ⟨1697, 1705, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_275 :
    b6r1_03bba_evBoxOk 6 ⟨1705, 1713, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_276 :
    b6r1_03bba_evBoxOk 6 ⟨1713, 1721, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_277 :
    b6r1_03bba_evBoxOk 6 ⟨1721, 1729, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_278 :
    b6r1_03bba_evBoxOk 6 ⟨1729, 1737, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_279 :
    b6r1_03bba_evBoxOk 6 ⟨1737, 1745, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_280 :
    b6r1_03bba_evBoxOk 6 ⟨1745, 1753, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_281 :
    b6r1_03bba_evBoxOk 6 ⟨1753, 1761, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_282 :
    b6r1_03bba_evBoxOk 6 ⟨1761, 1777, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_283 :
    b6r1_03bba_evBoxOk 6 ⟨1777, 1793, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_284 :
    b6r1_03bba_evBoxOk 6 ⟨1793, 1809, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_285 :
    b6r1_03bba_evBoxOk 6 ⟨1809, 1825, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_286 :
    b6r1_03bba_evBoxOk 6 ⟨1825, 1841, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_287 :
    b6r1_03bba_evBoxOk 6 ⟨1841, 1857, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_288 :
    b6r1_03bba_evBoxOk 6 ⟨1857, 1873, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_289 :
    b6r1_03bba_evBoxOk 6 ⟨1873, 1889, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_290 :
    b6r1_03bba_evBoxOk 6 ⟨1889, 1905, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_291 :
    b6r1_03bba_evBoxOk 6 ⟨1905, 1921, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_292 :
    b6r1_03bba_evBoxOk 6 ⟨1921, 1937, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_293 :
    b6r1_03bba_evBoxOk 6 ⟨1937, 1953, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_294 :
    b6r1_03bba_evBoxOk 6 ⟨1953, 1969, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_295 :
    b6r1_03bba_evBoxOk 6 ⟨1969, 1985, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_296 :
    b6r1_03bba_evBoxOk 6 ⟨1985, 2001, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_297 :
    b6r1_03bba_evBoxOk 6 ⟨2001, 2017, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_298 :
    b6r1_03bba_evBoxOk 6 ⟨2017, 2049, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_299 :
    b6r1_03bba_evBoxOk 6 ⟨2049, 2081, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_300 :
    b6r1_03bba_evBoxOk 6 ⟨2081, 2113, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_301 :
    b6r1_03bba_evBoxOk 6 ⟨2113, 2145, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_302 :
    b6r1_03bba_evBoxOk 6 ⟨2145, 2177, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_303 :
    b6r1_03bba_evBoxOk 6 ⟨2177, 2209, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_304 :
    b6r1_03bba_evBoxOk 6 ⟨2209, 2241, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_305 :
    b6r1_03bba_evBoxOk 6 ⟨2241, 2273, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_306 :
    b6r1_03bba_evBoxOk 6 ⟨2273, 2305, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_307 :
    b6r1_03bba_evBoxOk 6 ⟨2305, 2337, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_308 :
    b6r1_03bba_evBoxOk 6 ⟨2337, 2369, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_309 :
    b6r1_03bba_evBoxOk 6 ⟨2369, 2401, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_310 :
    b6r1_03bba_evBoxOk 6 ⟨2401, 2433, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_311 :
    b6r1_03bba_evBoxOk 6 ⟨2433, 2465, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_312 :
    b6r1_03bba_evBoxOk 6 ⟨2465, 2497, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_313 :
    b6r1_03bba_evBoxOk 6 ⟨2497, 2561, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_314 :
    b6r1_03bba_evBoxOk 6 ⟨2561, 2625, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_315 :
    b6r1_03bba_evBoxOk 6 ⟨2625, 2689, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_316 :
    b6r1_03bba_evBoxOk 6 ⟨2689, 2753, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_317 :
    b6r1_03bba_evBoxOk 6 ⟨2753, 2817, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_318 :
    b6r1_03bba_evBoxOk 6 ⟨2817, 2881, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_319 :
    b6r1_03bba_evBoxOk 6 ⟨2881, 2945, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_320 :
    b6r1_03bba_evBoxOk 6 ⟨2945, 3009, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_321 :
    b6r1_03bba_evBoxOk 6 ⟨3009, 3073, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_322 :
    b6r1_03bba_evBoxOk 6 ⟨3073, 3137, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_323 :
    b6r1_03bba_evBoxOk 6 ⟨3137, 3201, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_324 :
    b6r1_03bba_evBoxOk 6 ⟨3201, 3265, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_325 :
    b6r1_03bba_evBoxOk 6 ⟨3265, 3329, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_326 :
    b6r1_03bba_evBoxOk 6 ⟨3329, 3393, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_327 :
    b6r1_03bba_evBoxOk 6 ⟨3393, 3457, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_328 :
    b6r1_03bba_evBoxOk 6 ⟨3457, 3521, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_329 :
    b6r1_03bba_evBoxOk 6 ⟨3521, 3649, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_330 :
    b6r1_03bba_evBoxOk 6 ⟨3649, 3777, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_331 :
    b6r1_03bba_evBoxOk 6 ⟨3777, 3905, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_332 :
    b6r1_03bba_evBoxOk 6 ⟨3905, 4033, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_333 :
    b6r1_03bba_evBoxOk 6 ⟨4033, 4161, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_334 :
    b6r1_03bba_evBoxOk 6 ⟨4161, 4289, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_335 :
    b6r1_03bba_evBoxOk 6 ⟨4289, 4417, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_336 :
    b6r1_03bba_evBoxOk 6 ⟨4417, 4545, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_337 :
    b6r1_03bba_evBoxOk 6 ⟨4545, 4673, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_338 :
    b6r1_03bba_evBoxOk 6 ⟨4673, 4801, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_339 :
    b6r1_03bba_evBoxOk 6 ⟨4801, 4929, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_340 :
    b6r1_03bba_evBoxOk 6 ⟨4929, 5057, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_341 :
    b6r1_03bba_evBoxOk 6 ⟨5057, 5185, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_342 :
    b6r1_03bba_evBoxOk 6 ⟨5185, 5313, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_343 :
    b6r1_03bba_evBoxOk 6 ⟨5313, 5441, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_344 :
    b6r1_03bba_evBoxOk 6 ⟨5441, 5569, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_345 :
    b6r1_03bba_evBoxOk 6 ⟨5569, 5697, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_346 :
    b6r1_03bba_evBoxOk 6 ⟨5697, 5953, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_347 :
    b6r1_03bba_evBoxOk 6 ⟨5953, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      6 48 1
      1051 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      6 48 1
      7 1 (b6r1_03bba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_59 <|
  hr
private theorem b6r1_03bba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      6 48 1
      595 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      6 48 1
      1051 128 (b6r1_03bba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_119 <|
  hr
private theorem b6r1_03bba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      6 48 1
      1334 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      6 48 1
      595 64 (b6r1_03bba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_179 <|
  hr
private theorem b6r1_03bba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      6 48 1
      1521 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      6 48 1
      1334 128 (b6r1_03bba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_239 <|
  hr
private theorem b6r1_03bba_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      6 48 1
      2081 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      6 48 1
      1521 128 (b6r1_03bba_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_299 <|
  hr
private theorem b6r1_03bba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      6 48 1
      2081 128 b6r1_03bba_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bba_ev6_347 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r1_03bba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      6 48 1
      7 1 b6r1_03bba_ev6_boxes = true :=
  b6r1_03bba_ev6_ok_s0 <|
  b6r1_03bba_ev6_ok_s1 <|
  b6r1_03bba_ev6_ok_s2 <|
  b6r1_03bba_ev6_ok_s3 <|
  b6r1_03bba_ev6_ok_s4 <|
  b6r1_03bba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
