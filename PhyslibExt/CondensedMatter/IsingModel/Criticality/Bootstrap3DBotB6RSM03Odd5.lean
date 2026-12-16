/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM03Core

/-!
# Mixed Odd Chunk 5 for `[0.517625,0.51775]x[1.3993,1.3995]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6rsm_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_03_od5_0 :
    b6rsm_03_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_1 :
    b6rsm_03_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_2 :
    b6rsm_03_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_3 :
    b6rsm_03_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_4 :
    b6rsm_03_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_5 :
    b6rsm_03_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_6 :
    b6rsm_03_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_7 :
    b6rsm_03_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_8 :
    b6rsm_03_odBoxOk 5
      ⟨203, 204, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_9 :
    b6rsm_03_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_10 :
    b6rsm_03_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_11 :
    b6rsm_03_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_12 :
    b6rsm_03_odBoxOk 5
      ⟨411, 412, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_13 :
    b6rsm_03_odBoxOk 5
      ⟨412, 413, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_14 :
    b6rsm_03_odBoxOk 5
      ⟨826, 827, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_15 :
    b6rsm_03_odBoxOk 5
      ⟨827, 828, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_16 :
    b6rsm_03_odBoxOk 5
      ⟨828, 829, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_17 :
    b6rsm_03_odBoxOk 5
      ⟨829, 830, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_18 :
    b6rsm_03_odBoxOk 5
      ⟨830, 831, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_19 :
    b6rsm_03_odBoxOk 5
      ⟨831, 832, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_20 :
    b6rsm_03_odBoxOk 5
      ⟨832, 833, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_21 :
    b6rsm_03_odBoxOk 5
      ⟨833, 834, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_22 :
    b6rsm_03_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_23 :
    b6rsm_03_odBoxOk 5
      ⟨835, 836, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_24 :
    b6rsm_03_odBoxOk 5
      ⟨836, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_25 :
    b6rsm_03_odBoxOk 5
      ⟨837, 838, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_26 :
    b6rsm_03_odBoxOk 5
      ⟨838, 839, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_27 :
    b6rsm_03_odBoxOk 5
      ⟨839, 840, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_28 :
    b6rsm_03_odBoxOk 5
      ⟨840, 841, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_29 :
    b6rsm_03_odBoxOk 5
      ⟨841, 842, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_30 :
    b6rsm_03_odBoxOk 5
      ⟨842, 843, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_31 :
    b6rsm_03_odBoxOk 5
      ⟨843, 845, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_32 :
    b6rsm_03_odBoxOk 5
      ⟨845, 847, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_33 :
    b6rsm_03_odBoxOk 5
      ⟨847, 849, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_34 :
    b6rsm_03_odBoxOk 5
      ⟨849, 851, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_35 :
    b6rsm_03_odBoxOk 5
      ⟨851, 853, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_36 :
    b6rsm_03_odBoxOk 5
      ⟨853, 855, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_37 :
    b6rsm_03_odBoxOk 5
      ⟨855, 857, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_38 :
    b6rsm_03_odBoxOk 5
      ⟨857, 859, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_39 :
    b6rsm_03_odBoxOk 5
      ⟨859, 861, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_40 :
    b6rsm_03_odBoxOk 5
      ⟨861, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_41 :
    b6rsm_03_odBoxOk 5
      ⟨863, 865, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_42 :
    b6rsm_03_odBoxOk 5
      ⟨865, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_43 :
    b6rsm_03_odBoxOk 5
      ⟨867, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_44 :
    b6rsm_03_odBoxOk 5
      ⟨869, 871, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_45 :
    b6rsm_03_odBoxOk 5
      ⟨871, 873, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_46 :
    b6rsm_03_odBoxOk 5
      ⟨873, 875, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_47 :
    b6rsm_03_odBoxOk 5
      ⟨875, 877, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_48 :
    b6rsm_03_odBoxOk 5
      ⟨877, 879, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_49 :
    b6rsm_03_odBoxOk 5
      ⟨879, 881, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_50 :
    b6rsm_03_odBoxOk 5
      ⟨881, 883, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_51 :
    b6rsm_03_odBoxOk 5
      ⟨883, 884, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_52 :
    b6rsm_03_odBoxOk 5
      ⟨884, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_53 :
    b6rsm_03_odBoxOk 5
      ⟨885, 886, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_54 :
    b6rsm_03_odBoxOk 5
      ⟨886, 887, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_55 :
    b6rsm_03_odBoxOk 5
      ⟨887, 888, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_56 :
    b6rsm_03_odBoxOk 5
      ⟨888, 889, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_57 :
    b6rsm_03_odBoxOk 5
      ⟨889, 890, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_58 :
    b6rsm_03_odBoxOk 5
      ⟨890, 891, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_59 :
    b6rsm_03_odBoxOk 5
      ⟨891, 892, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_60 :
    b6rsm_03_odBoxOk 5
      ⟨892, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_61 :
    b6rsm_03_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_62 :
    b6rsm_03_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_63 :
    b6rsm_03_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_64 :
    b6rsm_03_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_65 :
    b6rsm_03_odBoxOk 5
      ⟨897, 898, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_66 :
    b6rsm_03_odBoxOk 5
      ⟨898, 899, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_67 :
    b6rsm_03_odBoxOk 5
      ⟨899, 901, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_68 :
    b6rsm_03_odBoxOk 5
      ⟨901, 903, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_69 :
    b6rsm_03_odBoxOk 5
      ⟨903, 905, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_70 :
    b6rsm_03_odBoxOk 5
      ⟨905, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_71 :
    b6rsm_03_odBoxOk 5
      ⟨907, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_72 :
    b6rsm_03_odBoxOk 5
      ⟨909, 911, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_73 :
    b6rsm_03_odBoxOk 5
      ⟨911, 913, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_74 :
    b6rsm_03_odBoxOk 5
      ⟨913, 915, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_75 :
    b6rsm_03_odBoxOk 5
      ⟨915, 919, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_76 :
    b6rsm_03_odBoxOk 5
      ⟨919, 923, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_77 :
    b6rsm_03_odBoxOk 5
      ⟨923, 927, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_78 :
    b6rsm_03_odBoxOk 5
      ⟨927, 931, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_79 :
    b6rsm_03_odBoxOk 5
      ⟨931, 935, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_80 :
    b6rsm_03_odBoxOk 5
      ⟨935, 939, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_81 :
    b6rsm_03_odBoxOk 5
      ⟨939, 943, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_82 :
    b6rsm_03_odBoxOk 5
      ⟨943, 947, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_83 :
    b6rsm_03_odBoxOk 5
      ⟨947, 955, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_84 :
    b6rsm_03_odBoxOk 5
      ⟨955, 963, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_85 :
    b6rsm_03_odBoxOk 5
      ⟨963, 971, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_86 :
    b6rsm_03_odBoxOk 5
      ⟨971, 979, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_87 :
    b6rsm_03_odBoxOk 5
      ⟨979, 987, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_88 :
    b6rsm_03_odBoxOk 5
      ⟨987, 995, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_89 :
    b6rsm_03_odBoxOk 5
      ⟨995, 1003, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_90 :
    b6rsm_03_odBoxOk 5
      ⟨1003, 1011, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_91 :
    b6rsm_03_odBoxOk 5
      ⟨1011, 1027, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_92 :
    b6rsm_03_odBoxOk 5
      ⟨1027, 1043, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_93 :
    b6rsm_03_odBoxOk 5
      ⟨1043, 1059, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_94 :
    b6rsm_03_odBoxOk 5
      ⟨1059, 1075, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_95 :
    b6rsm_03_odBoxOk 5
      ⟨1075, 1091, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_96 :
    b6rsm_03_odBoxOk 5
      ⟨1091, 1107, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_97 :
    b6rsm_03_odBoxOk 5
      ⟨1107, 1123, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_98 :
    b6rsm_03_odBoxOk 5
      ⟨1123, 1139, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_99 :
    b6rsm_03_odBoxOk 5
      ⟨1139, 1155, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_100 :
    b6rsm_03_odBoxOk 5
      ⟨1155, 1187, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_101 :
    b6rsm_03_odBoxOk 5
      ⟨1187, 1219, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_102 :
    b6rsm_03_odBoxOk 5
      ⟨1219, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_103 :
    b6rsm_03_odBoxOk 5
      ⟨1251, 1283, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_104 :
    b6rsm_03_odBoxOk 5
      ⟨1283, 1315, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_105 :
    b6rsm_03_odBoxOk 5
      ⟨1315, 1347, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_106 :
    b6rsm_03_odBoxOk 5
      ⟨1347, 1379, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_107 :
    b6rsm_03_odBoxOk 5
      ⟨1379, 1411, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_108 :
    b6rsm_03_odBoxOk 5
      ⟨1411, 1443, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_109 :
    b6rsm_03_odBoxOk 5
      ⟨1443, 1475, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_110 :
    b6rsm_03_odBoxOk 5
      ⟨1475, 1507, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_111 :
    b6rsm_03_odBoxOk 5
      ⟨1507, 1539, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_112 :
    b6rsm_03_odBoxOk 5
      ⟨1539, 1603, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_113 :
    b6rsm_03_odBoxOk 5
      ⟨1603, 1667, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_114 :
    b6rsm_03_odBoxOk 5
      ⟨1667, 1731, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_115 :
    b6rsm_03_odBoxOk 5
      ⟨1731, 1795, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_116 :
    b6rsm_03_odBoxOk 5
      ⟨1795, 1859, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_117 :
    b6rsm_03_odBoxOk 5
      ⟨1859, 1923, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_118 :
    b6rsm_03_odBoxOk 5
      ⟨1923, 1987, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_119 :
    b6rsm_03_odBoxOk 5
      ⟨1987, 2051, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_120 :
    b6rsm_03_odBoxOk 5
      ⟨2051, 2115, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_121 :
    b6rsm_03_odBoxOk 5
      ⟨2115, 2179, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_122 :
    b6rsm_03_odBoxOk 5
      ⟨2179, 2243, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_123 :
    b6rsm_03_odBoxOk 5
      ⟨2243, 2307, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_124 :
    b6rsm_03_odBoxOk 5
      ⟨2307, 2371, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_125 :
    b6rsm_03_odBoxOk 5
      ⟨2371, 2499, 128, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_126 :
    b6rsm_03_odBoxOk 5
      ⟨2499, 2627, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_127 :
    b6rsm_03_odBoxOk 5
      ⟨2627, 2755, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_128 :
    b6rsm_03_odBoxOk 5
      ⟨2755, 2883, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_129 :
    b6rsm_03_odBoxOk 5
      ⟨2883, 3011, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_130 :
    b6rsm_03_odBoxOk 5
      ⟨3011, 3139, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_131 :
    b6rsm_03_odBoxOk 5
      ⟨3139, 3267, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_132 :
    b6rsm_03_odBoxOk 5
      ⟨3267, 3395, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_133 :
    b6rsm_03_odBoxOk 5
      ⟨3395, 3523, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_134 :
    b6rsm_03_odBoxOk 5
      ⟨3523, 3651, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_135 :
    b6rsm_03_odBoxOk 5
      ⟨3651, 3779, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_136 :
    b6rsm_03_odBoxOk 5
      ⟨3779, 4035, 128, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_137 :
    b6rsm_03_odBoxOk 5
      ⟨4035, 4291, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_138 :
    b6rsm_03_odBoxOk 5
      ⟨4291, 4547, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_139 :
    b6rsm_03_odBoxOk 5
      ⟨4547, 4803, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_140 :
    b6rsm_03_odBoxOk 5
      ⟨4803, 5059, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_141 :
    b6rsm_03_odBoxOk 5
      ⟨5059, 5315, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_142 :
    b6rsm_03_odBoxOk 5
      ⟨5315, 5571, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_143 :
    b6rsm_03_odBoxOk 5
      ⟨5571, 5827, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_144 :
    b6rsm_03_odBoxOk 5
      ⟨5827, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_03_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_03_pPos b6rsm_03_pNeg b6rsm_03_pPosCol b6rsm_03_pNegCol
      20705 20710 55972 55980 40000 5
      48 1
      892 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_03_pPos b6rsm_03_pNeg b6rsm_03_pPosCol b6rsm_03_pNegCol
      20705 20710 55972 55980 40000 5
      48 1
      6 1 (b6rsm_03_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_59 <|
  hr
private theorem b6rsm_03_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_03_pPos b6rsm_03_pNeg b6rsm_03_pPosCol b6rsm_03_pNegCol
      20705 20710 55972 55980 40000 5
      48 1
      2051 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_03_pPos b6rsm_03_pNeg b6rsm_03_pPosCol b6rsm_03_pNegCol
      20705 20710 55972 55980 40000 5
      48 1
      892 128 (b6rsm_03_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_119 <|
  hr
private theorem b6rsm_03_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_03_pPos b6rsm_03_pNeg b6rsm_03_pPosCol b6rsm_03_pNegCol
      20705 20710 55972 55980 40000 5
      48 1
      2051 128 b6rsm_03_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_03_od5_144 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rsm_03_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_03_pPos b6rsm_03_pNeg b6rsm_03_pPosCol b6rsm_03_pNegCol
      20705 20710 55972 55980 40000 5
      48 1
      6 1 b6rsm_03_od5_boxes = true :=
  b6rsm_03_od5_ok_s0 <|
  b6rsm_03_od5_ok_s1 <|
  b6rsm_03_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
