/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BS01Core

/-!
# Mixed Odd Chunk 5 for `[0.5177,0.5184]x[1.3915,1.392]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b5bs_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bs_01_od5_0 :
    b5bs_01_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_1 :
    b5bs_01_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_2 :
    b5bs_01_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_3 :
    b5bs_01_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_4 :
    b5bs_01_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_5 :
    b5bs_01_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_6 :
    b5bs_01_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_7 :
    b5bs_01_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_8 :
    b5bs_01_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_9 :
    b5bs_01_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_10 :
    b5bs_01_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_11 :
    b5bs_01_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_12 :
    b5bs_01_odBoxOk 5
      ⟨409, 410, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_13 :
    b5bs_01_odBoxOk 5
      ⟨410, 411, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_14 :
    b5bs_01_odBoxOk 5
      ⟨411, 412, 64, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_15 :
    b5bs_01_odBoxOk 5
      ⟨412, 413, 64, 42, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_16 :
    b5bs_01_odBoxOk 5
      ⟨413, 414, 64, 42, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_17 :
    b5bs_01_odBoxOk 5
      ⟨414, 415, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_18 :
    b5bs_01_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_19 :
    b5bs_01_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_20 :
    b5bs_01_odBoxOk 5
      ⟨833, 834, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_21 :
    b5bs_01_odBoxOk 5
      ⟨834, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_22 :
    b5bs_01_odBoxOk 5
      ⟨835, 836, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_23 :
    b5bs_01_odBoxOk 5
      ⟨418, 419, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_24 :
    b5bs_01_odBoxOk 5
      ⟨419, 420, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_25 :
    b5bs_01_odBoxOk 5
      ⟨420, 421, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_26 :
    b5bs_01_odBoxOk 5
      ⟨421, 422, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_27 :
    b5bs_01_odBoxOk 5
      ⟨422, 423, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_28 :
    b5bs_01_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_29 :
    b5bs_01_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_30 :
    b5bs_01_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_31 :
    b5bs_01_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_32 :
    b5bs_01_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_33 :
    b5bs_01_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_34 :
    b5bs_01_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_35 :
    b5bs_01_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_36 :
    b5bs_01_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_37 :
    b5bs_01_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_38 :
    b5bs_01_odBoxOk 5
      ⟨433, 434, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_39 :
    b5bs_01_odBoxOk 5
      ⟨434, 435, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_40 :
    b5bs_01_odBoxOk 5
      ⟨435, 436, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_41 :
    b5bs_01_odBoxOk 5
      ⟨436, 437, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_42 :
    b5bs_01_odBoxOk 5
      ⟨437, 438, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_43 :
    b5bs_01_odBoxOk 5
      ⟨876, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_44 :
    b5bs_01_odBoxOk 5
      ⟨877, 878, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_45 :
    b5bs_01_odBoxOk 5
      ⟨878, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_46 :
    b5bs_01_odBoxOk 5
      ⟨879, 880, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_47 :
    b5bs_01_odBoxOk 5
      ⟨880, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_48 :
    b5bs_01_odBoxOk 5
      ⟨881, 882, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_49 :
    b5bs_01_odBoxOk 5
      ⟨882, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_50 :
    b5bs_01_odBoxOk 5
      ⟨883, 884, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_51 :
    b5bs_01_odBoxOk 5
      ⟨884, 885, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_52 :
    b5bs_01_odBoxOk 5
      ⟨885, 886, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_53 :
    b5bs_01_odBoxOk 5
      ⟨886, 887, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_54 :
    b5bs_01_odBoxOk 5
      ⟨887, 888, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_55 :
    b5bs_01_odBoxOk 5
      ⟨888, 889, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_56 :
    b5bs_01_odBoxOk 5
      ⟨889, 890, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_57 :
    b5bs_01_odBoxOk 5
      ⟨890, 891, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_58 :
    b5bs_01_odBoxOk 5
      ⟨891, 892, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_59 :
    b5bs_01_odBoxOk 5
      ⟨892, 893, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_60 :
    b5bs_01_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_61 :
    b5bs_01_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_62 :
    b5bs_01_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_63 :
    b5bs_01_odBoxOk 5
      ⟨896, 897, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_64 :
    b5bs_01_odBoxOk 5
      ⟨897, 899, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_65 :
    b5bs_01_odBoxOk 5
      ⟨899, 901, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_66 :
    b5bs_01_odBoxOk 5
      ⟨901, 903, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_67 :
    b5bs_01_odBoxOk 5
      ⟨903, 905, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_68 :
    b5bs_01_odBoxOk 5
      ⟨905, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_69 :
    b5bs_01_odBoxOk 5
      ⟨907, 909, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_70 :
    b5bs_01_odBoxOk 5
      ⟨909, 911, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_71 :
    b5bs_01_odBoxOk 5
      ⟨911, 913, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_72 :
    b5bs_01_odBoxOk 5
      ⟨913, 917, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_73 :
    b5bs_01_odBoxOk 5
      ⟨917, 921, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_74 :
    b5bs_01_odBoxOk 5
      ⟨921, 925, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_75 :
    b5bs_01_odBoxOk 5
      ⟨925, 929, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_76 :
    b5bs_01_odBoxOk 5
      ⟨929, 933, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_77 :
    b5bs_01_odBoxOk 5
      ⟨933, 937, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_78 :
    b5bs_01_odBoxOk 5
      ⟨937, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_79 :
    b5bs_01_odBoxOk 5
      ⟨941, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_80 :
    b5bs_01_odBoxOk 5
      ⟨945, 953, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_81 :
    b5bs_01_odBoxOk 5
      ⟨953, 961, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_82 :
    b5bs_01_odBoxOk 5
      ⟨961, 969, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_83 :
    b5bs_01_odBoxOk 5
      ⟨969, 977, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_84 :
    b5bs_01_odBoxOk 5
      ⟨977, 985, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_85 :
    b5bs_01_odBoxOk 5
      ⟨985, 993, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_86 :
    b5bs_01_odBoxOk 5
      ⟨993, 1001, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_87 :
    b5bs_01_odBoxOk 5
      ⟨1001, 1009, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_88 :
    b5bs_01_odBoxOk 5
      ⟨1009, 1025, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_89 :
    b5bs_01_odBoxOk 5
      ⟨1025, 1041, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_90 :
    b5bs_01_odBoxOk 5
      ⟨1041, 1057, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_91 :
    b5bs_01_odBoxOk 5
      ⟨1057, 1073, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_92 :
    b5bs_01_odBoxOk 5
      ⟨1073, 1089, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_93 :
    b5bs_01_odBoxOk 5
      ⟨1089, 1105, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_94 :
    b5bs_01_odBoxOk 5
      ⟨1105, 1121, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_95 :
    b5bs_01_odBoxOk 5
      ⟨1121, 1137, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_96 :
    b5bs_01_odBoxOk 5
      ⟨1137, 1153, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_97 :
    b5bs_01_odBoxOk 5
      ⟨1153, 1169, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_98 :
    b5bs_01_odBoxOk 5
      ⟨1169, 1201, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_99 :
    b5bs_01_odBoxOk 5
      ⟨1201, 1233, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_100 :
    b5bs_01_odBoxOk 5
      ⟨1233, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_101 :
    b5bs_01_odBoxOk 5
      ⟨1265, 1297, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_102 :
    b5bs_01_odBoxOk 5
      ⟨1297, 1329, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_103 :
    b5bs_01_odBoxOk 5
      ⟨1329, 1361, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_104 :
    b5bs_01_odBoxOk 5
      ⟨1361, 1393, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_105 :
    b5bs_01_odBoxOk 5
      ⟨1393, 1425, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_106 :
    b5bs_01_odBoxOk 5
      ⟨1425, 1457, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_107 :
    b5bs_01_odBoxOk 5
      ⟨1457, 1489, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_108 :
    b5bs_01_odBoxOk 5
      ⟨1489, 1521, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_109 :
    b5bs_01_odBoxOk 5
      ⟨1521, 1553, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_110 :
    b5bs_01_odBoxOk 5
      ⟨1553, 1585, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_111 :
    b5bs_01_odBoxOk 5
      ⟨1585, 1617, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_112 :
    b5bs_01_odBoxOk 5
      ⟨1617, 1649, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_113 :
    b5bs_01_odBoxOk 5
      ⟨1649, 1713, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_114 :
    b5bs_01_odBoxOk 5
      ⟨1713, 1777, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_115 :
    b5bs_01_odBoxOk 5
      ⟨1777, 1841, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_116 :
    b5bs_01_odBoxOk 5
      ⟨1841, 1905, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_117 :
    b5bs_01_odBoxOk 5
      ⟨1905, 1969, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_118 :
    b5bs_01_odBoxOk 5
      ⟨1969, 2033, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_119 :
    b5bs_01_odBoxOk 5
      ⟨2033, 2097, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_120 :
    b5bs_01_odBoxOk 5
      ⟨2097, 2161, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_121 :
    b5bs_01_odBoxOk 5
      ⟨2161, 2225, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_122 :
    b5bs_01_odBoxOk 5
      ⟨2225, 2289, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_123 :
    b5bs_01_odBoxOk 5
      ⟨2289, 2353, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_124 :
    b5bs_01_odBoxOk 5
      ⟨2353, 2417, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_125 :
    b5bs_01_odBoxOk 5
      ⟨2417, 2481, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_126 :
    b5bs_01_odBoxOk 5
      ⟨2481, 2545, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_127 :
    b5bs_01_odBoxOk 5
      ⟨2545, 2673, 128, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_128 :
    b5bs_01_odBoxOk 5
      ⟨2673, 2801, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_129 :
    b5bs_01_odBoxOk 5
      ⟨2801, 2929, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_130 :
    b5bs_01_odBoxOk 5
      ⟨2929, 3057, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_131 :
    b5bs_01_odBoxOk 5
      ⟨3057, 3185, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_132 :
    b5bs_01_odBoxOk 5
      ⟨3185, 3313, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_133 :
    b5bs_01_odBoxOk 5
      ⟨3313, 3441, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_134 :
    b5bs_01_odBoxOk 5
      ⟨3441, 3569, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_135 :
    b5bs_01_odBoxOk 5
      ⟨3569, 3697, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_136 :
    b5bs_01_odBoxOk 5
      ⟨3697, 3825, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_137 :
    b5bs_01_odBoxOk 5
      ⟨3825, 3953, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_138 :
    b5bs_01_odBoxOk 5
      ⟨3953, 4209, 128, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_139 :
    b5bs_01_odBoxOk 5
      ⟨4209, 4465, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_140 :
    b5bs_01_odBoxOk 5
      ⟨4465, 4721, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_141 :
    b5bs_01_odBoxOk 5
      ⟨4721, 4977, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_142 :
    b5bs_01_odBoxOk 5
      ⟨4977, 5233, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_143 :
    b5bs_01_odBoxOk 5
      ⟨5233, 5489, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_144 :
    b5bs_01_odBoxOk 5
      ⟨5489, 5745, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_145 :
    b5bs_01_odBoxOk 5
      ⟨5745, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 5
      48 1
      893 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 5
      48 1
      6 1 (b5bs_01_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_59 <|
  hr
private theorem b5bs_01_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 5
      48 1
      2097 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 5
      48 1
      893 128 (b5bs_01_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_119 <|
  hr
private theorem b5bs_01_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 5
      48 1
      2097 128 b5bs_01_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od5_145 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bs_01_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 5
      48 1
      6 1 b5bs_01_od5_boxes = true :=
  b5bs_01_od5_ok_s0 <|
  b5bs_01_od5_ok_s1 <|
  b5bs_01_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
