/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB05baCore

/-!
# Mixed Odd Chunk 5 for `[0.5165,0.517]x[1.380313,1.381094]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9abb_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_05ba_od5_0 :
    m9abb_05ba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_1 :
    m9abb_05ba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_2 :
    m9abb_05ba_odBoxOk 5
      ⟨98, 99, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_3 :
    m9abb_05ba_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_4 :
    m9abb_05ba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_5 :
    m9abb_05ba_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_6 :
    m9abb_05ba_odBoxOk 5
      ⟨201, 202, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_7 :
    m9abb_05ba_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_8 :
    m9abb_05ba_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_9 :
    m9abb_05ba_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_10 :
    m9abb_05ba_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_11 :
    m9abb_05ba_odBoxOk 5
      ⟨408, 409, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_12 :
    m9abb_05ba_odBoxOk 5
      ⟨409, 410, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_13 :
    m9abb_05ba_odBoxOk 5
      ⟨820, 821, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_14 :
    m9abb_05ba_odBoxOk 5
      ⟨821, 822, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_15 :
    m9abb_05ba_odBoxOk 5
      ⟨822, 823, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_16 :
    m9abb_05ba_odBoxOk 5
      ⟨823, 824, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_17 :
    m9abb_05ba_odBoxOk 5
      ⟨824, 825, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_18 :
    m9abb_05ba_odBoxOk 5
      ⟨825, 826, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_19 :
    m9abb_05ba_odBoxOk 5
      ⟨413, 414, 64, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_20 :
    m9abb_05ba_odBoxOk 5
      ⟨414, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_21 :
    m9abb_05ba_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_22 :
    m9abb_05ba_odBoxOk 5
      ⟨832, 833, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_23 :
    m9abb_05ba_odBoxOk 5
      ⟨833, 834, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_24 :
    m9abb_05ba_odBoxOk 5
      ⟨417, 418, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_25 :
    m9abb_05ba_odBoxOk 5
      ⟨418, 419, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_26 :
    m9abb_05ba_odBoxOk 5
      ⟨419, 420, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_27 :
    m9abb_05ba_odBoxOk 5
      ⟨420, 421, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_28 :
    m9abb_05ba_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_29 :
    m9abb_05ba_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_30 :
    m9abb_05ba_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_31 :
    m9abb_05ba_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_32 :
    m9abb_05ba_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_33 :
    m9abb_05ba_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_34 :
    m9abb_05ba_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_35 :
    m9abb_05ba_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_36 :
    m9abb_05ba_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_37 :
    m9abb_05ba_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_38 :
    m9abb_05ba_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_39 :
    m9abb_05ba_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_40 :
    m9abb_05ba_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_41 :
    m9abb_05ba_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_42 :
    m9abb_05ba_odBoxOk 5
      ⟨435, 436, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_43 :
    m9abb_05ba_odBoxOk 5
      ⟨436, 437, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_44 :
    m9abb_05ba_odBoxOk 5
      ⟨437, 438, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_45 :
    m9abb_05ba_odBoxOk 5
      ⟨876, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_46 :
    m9abb_05ba_odBoxOk 5
      ⟨877, 878, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_47 :
    m9abb_05ba_odBoxOk 5
      ⟨878, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_48 :
    m9abb_05ba_odBoxOk 5
      ⟨879, 880, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_49 :
    m9abb_05ba_odBoxOk 5
      ⟨880, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_50 :
    m9abb_05ba_odBoxOk 5
      ⟨881, 882, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_51 :
    m9abb_05ba_odBoxOk 5
      ⟨882, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_52 :
    m9abb_05ba_odBoxOk 5
      ⟨883, 884, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_53 :
    m9abb_05ba_odBoxOk 5
      ⟨884, 885, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_54 :
    m9abb_05ba_odBoxOk 5
      ⟨885, 886, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_55 :
    m9abb_05ba_odBoxOk 5
      ⟨886, 887, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_56 :
    m9abb_05ba_odBoxOk 5
      ⟨887, 888, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_57 :
    m9abb_05ba_odBoxOk 5
      ⟨888, 889, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_58 :
    m9abb_05ba_odBoxOk 5
      ⟨889, 890, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_59 :
    m9abb_05ba_odBoxOk 5
      ⟨890, 891, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_60 :
    m9abb_05ba_odBoxOk 5
      ⟨891, 892, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_61 :
    m9abb_05ba_odBoxOk 5
      ⟨892, 893, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_62 :
    m9abb_05ba_odBoxOk 5
      ⟨893, 894, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_63 :
    m9abb_05ba_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_64 :
    m9abb_05ba_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_65 :
    m9abb_05ba_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_66 :
    m9abb_05ba_odBoxOk 5
      ⟨897, 898, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_67 :
    m9abb_05ba_odBoxOk 5
      ⟨898, 899, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_68 :
    m9abb_05ba_odBoxOk 5
      ⟨899, 901, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_69 :
    m9abb_05ba_odBoxOk 5
      ⟨901, 903, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_70 :
    m9abb_05ba_odBoxOk 5
      ⟨903, 905, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_71 :
    m9abb_05ba_odBoxOk 5
      ⟨905, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_72 :
    m9abb_05ba_odBoxOk 5
      ⟨907, 909, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_73 :
    m9abb_05ba_odBoxOk 5
      ⟨909, 911, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_74 :
    m9abb_05ba_odBoxOk 5
      ⟨911, 913, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_75 :
    m9abb_05ba_odBoxOk 5
      ⟨913, 915, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_76 :
    m9abb_05ba_odBoxOk 5
      ⟨915, 919, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_77 :
    m9abb_05ba_odBoxOk 5
      ⟨919, 923, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_78 :
    m9abb_05ba_odBoxOk 5
      ⟨923, 927, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_79 :
    m9abb_05ba_odBoxOk 5
      ⟨927, 931, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_80 :
    m9abb_05ba_odBoxOk 5
      ⟨931, 935, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_81 :
    m9abb_05ba_odBoxOk 5
      ⟨935, 939, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_82 :
    m9abb_05ba_odBoxOk 5
      ⟨939, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_83 :
    m9abb_05ba_odBoxOk 5
      ⟨943, 947, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_84 :
    m9abb_05ba_odBoxOk 5
      ⟨947, 955, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_85 :
    m9abb_05ba_odBoxOk 5
      ⟨955, 963, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_86 :
    m9abb_05ba_odBoxOk 5
      ⟨963, 971, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_87 :
    m9abb_05ba_odBoxOk 5
      ⟨971, 979, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_88 :
    m9abb_05ba_odBoxOk 5
      ⟨979, 987, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_89 :
    m9abb_05ba_odBoxOk 5
      ⟨987, 995, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_90 :
    m9abb_05ba_odBoxOk 5
      ⟨995, 1003, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_91 :
    m9abb_05ba_odBoxOk 5
      ⟨1003, 1011, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_92 :
    m9abb_05ba_odBoxOk 5
      ⟨1011, 1019, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_93 :
    m9abb_05ba_odBoxOk 5
      ⟨1019, 1035, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_94 :
    m9abb_05ba_odBoxOk 5
      ⟨1035, 1051, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_95 :
    m9abb_05ba_odBoxOk 5
      ⟨1051, 1067, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_96 :
    m9abb_05ba_odBoxOk 5
      ⟨1067, 1083, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_97 :
    m9abb_05ba_odBoxOk 5
      ⟨1083, 1099, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_98 :
    m9abb_05ba_odBoxOk 5
      ⟨1099, 1115, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_99 :
    m9abb_05ba_odBoxOk 5
      ⟨1115, 1131, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_100 :
    m9abb_05ba_odBoxOk 5
      ⟨1131, 1147, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_101 :
    m9abb_05ba_odBoxOk 5
      ⟨1147, 1163, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_102 :
    m9abb_05ba_odBoxOk 5
      ⟨1163, 1179, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_103 :
    m9abb_05ba_odBoxOk 5
      ⟨1179, 1195, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_104 :
    m9abb_05ba_odBoxOk 5
      ⟨1195, 1211, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_105 :
    m9abb_05ba_odBoxOk 5
      ⟨1211, 1243, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_106 :
    m9abb_05ba_odBoxOk 5
      ⟨1243, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_107 :
    m9abb_05ba_odBoxOk 5
      ⟨1275, 1307, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_108 :
    m9abb_05ba_odBoxOk 5
      ⟨1307, 1339, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_109 :
    m9abb_05ba_odBoxOk 5
      ⟨1339, 1371, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_110 :
    m9abb_05ba_odBoxOk 5
      ⟨1371, 1403, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_111 :
    m9abb_05ba_odBoxOk 5
      ⟨1403, 1435, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_112 :
    m9abb_05ba_odBoxOk 5
      ⟨1435, 1467, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_113 :
    m9abb_05ba_odBoxOk 5
      ⟨1467, 1499, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_114 :
    m9abb_05ba_odBoxOk 5
      ⟨1499, 1531, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_115 :
    m9abb_05ba_odBoxOk 5
      ⟨1531, 1563, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_116 :
    m9abb_05ba_odBoxOk 5
      ⟨1563, 1595, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_117 :
    m9abb_05ba_odBoxOk 5
      ⟨1595, 1627, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_118 :
    m9abb_05ba_odBoxOk 5
      ⟨1627, 1659, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_119 :
    m9abb_05ba_odBoxOk 5
      ⟨1659, 1691, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_120 :
    m9abb_05ba_odBoxOk 5
      ⟨1691, 1723, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_121 :
    m9abb_05ba_odBoxOk 5
      ⟨1723, 1755, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_122 :
    m9abb_05ba_odBoxOk 5
      ⟨1755, 1787, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_123 :
    m9abb_05ba_odBoxOk 5
      ⟨1787, 1819, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_124 :
    m9abb_05ba_odBoxOk 5
      ⟨1819, 1883, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_125 :
    m9abb_05ba_odBoxOk 5
      ⟨1883, 1947, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_126 :
    m9abb_05ba_odBoxOk 5
      ⟨1947, 2011, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_127 :
    m9abb_05ba_odBoxOk 5
      ⟨2011, 2075, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_128 :
    m9abb_05ba_odBoxOk 5
      ⟨2075, 2139, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_129 :
    m9abb_05ba_odBoxOk 5
      ⟨2139, 2203, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_130 :
    m9abb_05ba_odBoxOk 5
      ⟨2203, 2267, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_131 :
    m9abb_05ba_odBoxOk 5
      ⟨2267, 2331, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_132 :
    m9abb_05ba_odBoxOk 5
      ⟨2331, 2395, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_133 :
    m9abb_05ba_odBoxOk 5
      ⟨2395, 2459, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_134 :
    m9abb_05ba_odBoxOk 5
      ⟨2459, 2523, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_135 :
    m9abb_05ba_odBoxOk 5
      ⟨2523, 2587, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_136 :
    m9abb_05ba_odBoxOk 5
      ⟨2587, 2651, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_137 :
    m9abb_05ba_odBoxOk 5
      ⟨2651, 2715, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_138 :
    m9abb_05ba_odBoxOk 5
      ⟨2715, 2779, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_139 :
    m9abb_05ba_odBoxOk 5
      ⟨2779, 2843, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_140 :
    m9abb_05ba_odBoxOk 5
      ⟨2843, 2907, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_141 :
    m9abb_05ba_odBoxOk 5
      ⟨2907, 3035, 128, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_142 :
    m9abb_05ba_odBoxOk 5
      ⟨3035, 3163, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_143 :
    m9abb_05ba_odBoxOk 5
      ⟨3163, 3291, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_144 :
    m9abb_05ba_odBoxOk 5
      ⟨3291, 3419, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_145 :
    m9abb_05ba_odBoxOk 5
      ⟨3419, 3547, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_146 :
    m9abb_05ba_odBoxOk 5
      ⟨3547, 3675, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_147 :
    m9abb_05ba_odBoxOk 5
      ⟨3675, 3803, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_148 :
    m9abb_05ba_odBoxOk 5
      ⟨3803, 3931, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_149 :
    m9abb_05ba_odBoxOk 5
      ⟨3931, 4059, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_150 :
    m9abb_05ba_odBoxOk 5
      ⟨4059, 4187, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_151 :
    m9abb_05ba_odBoxOk 5
      ⟨4187, 4315, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_152 :
    m9abb_05ba_odBoxOk 5
      ⟨4315, 4443, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_153 :
    m9abb_05ba_odBoxOk 5
      ⟨4443, 4571, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_154 :
    m9abb_05ba_odBoxOk 5
      ⟨4571, 4827, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_155 :
    m9abb_05ba_odBoxOk 5
      ⟨4827, 5083, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_156 :
    m9abb_05ba_odBoxOk 5
      ⟨5083, 5339, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_157 :
    m9abb_05ba_odBoxOk 5
      ⟨5339, 5595, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_158 :
    m9abb_05ba_odBoxOk 5
      ⟨5595, 5851, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_159 :
    m9abb_05ba_odBoxOk 5
      ⟨5851, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 5
      48 1
      891 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 5
      48 1
      6 1 (m9abb_05ba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_59 <|
  hr
private theorem m9abb_05ba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 5
      48 1
      1691 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 5
      48 1
      891 128 (m9abb_05ba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_119 <|
  hr
private theorem m9abb_05ba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 5
      48 1
      1691 128 m9abb_05ba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od5_159 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_05ba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 5
      48 1
      6 1 m9abb_05ba_od5_boxes = true :=
  m9abb_05ba_od5_ok_s0 <|
  m9abb_05ba_od5_ok_s1 <|
  m9abb_05ba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
