/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ01Core

/-!
# Mixed Odd Chunk 5 for `[0.517,0.51735]x[1.396,1.3962]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6rq_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_01_od5_0 :
    b6rq_01_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_1 :
    b6rq_01_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_2 :
    b6rq_01_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_3 :
    b6rq_01_odBoxOk 5
      ⟨99, 100, 16, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_4 :
    b6rq_01_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_5 :
    b6rq_01_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_6 :
    b6rq_01_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_7 :
    b6rq_01_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_8 :
    b6rq_01_odBoxOk 5
      ⟨204, 205, 32, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_9 :
    b6rq_01_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_10 :
    b6rq_01_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_11 :
    b6rq_01_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_12 :
    b6rq_01_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_13 :
    b6rq_01_odBoxOk 5
      ⟨414, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_14 :
    b6rq_01_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_15 :
    b6rq_01_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_16 :
    b6rq_01_odBoxOk 5
      ⟨833, 834, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_17 :
    b6rq_01_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_18 :
    b6rq_01_odBoxOk 5
      ⟨835, 836, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_19 :
    b6rq_01_odBoxOk 5
      ⟨836, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_20 :
    b6rq_01_odBoxOk 5
      ⟨837, 838, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_21 :
    b6rq_01_odBoxOk 5
      ⟨838, 839, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_22 :
    b6rq_01_odBoxOk 5
      ⟨839, 840, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_23 :
    b6rq_01_odBoxOk 5
      ⟨840, 841, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_24 :
    b6rq_01_odBoxOk 5
      ⟨841, 842, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_25 :
    b6rq_01_odBoxOk 5
      ⟨842, 843, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_26 :
    b6rq_01_odBoxOk 5
      ⟨843, 844, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_27 :
    b6rq_01_odBoxOk 5
      ⟨844, 845, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_28 :
    b6rq_01_odBoxOk 5
      ⟨845, 846, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_29 :
    b6rq_01_odBoxOk 5
      ⟨846, 847, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_30 :
    b6rq_01_odBoxOk 5
      ⟨847, 848, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_31 :
    b6rq_01_odBoxOk 5
      ⟨848, 849, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_32 :
    b6rq_01_odBoxOk 5
      ⟨849, 850, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_33 :
    b6rq_01_odBoxOk 5
      ⟨850, 851, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_34 :
    b6rq_01_odBoxOk 5
      ⟨851, 852, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_35 :
    b6rq_01_odBoxOk 5
      ⟨426, 427, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_36 :
    b6rq_01_odBoxOk 5
      ⟨427, 428, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_37 :
    b6rq_01_odBoxOk 5
      ⟨428, 429, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_38 :
    b6rq_01_odBoxOk 5
      ⟨429, 430, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_39 :
    b6rq_01_odBoxOk 5
      ⟨430, 431, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_40 :
    b6rq_01_odBoxOk 5
      ⟨431, 432, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_41 :
    b6rq_01_odBoxOk 5
      ⟨432, 433, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_42 :
    b6rq_01_odBoxOk 5
      ⟨433, 434, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_43 :
    b6rq_01_odBoxOk 5
      ⟨434, 435, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_44 :
    b6rq_01_odBoxOk 5
      ⟨435, 436, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_45 :
    b6rq_01_odBoxOk 5
      ⟨436, 437, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_46 :
    b6rq_01_odBoxOk 5
      ⟨437, 438, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_47 :
    b6rq_01_odBoxOk 5
      ⟨438, 439, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_48 :
    b6rq_01_odBoxOk 5
      ⟨439, 440, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_49 :
    b6rq_01_odBoxOk 5
      ⟨440, 441, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_50 :
    b6rq_01_odBoxOk 5
      ⟨441, 442, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_51 :
    b6rq_01_odBoxOk 5
      ⟨884, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_52 :
    b6rq_01_odBoxOk 5
      ⟨885, 886, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_53 :
    b6rq_01_odBoxOk 5
      ⟨886, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_54 :
    b6rq_01_odBoxOk 5
      ⟨887, 888, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_55 :
    b6rq_01_odBoxOk 5
      ⟨888, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_56 :
    b6rq_01_odBoxOk 5
      ⟨889, 890, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_57 :
    b6rq_01_odBoxOk 5
      ⟨890, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_58 :
    b6rq_01_odBoxOk 5
      ⟨891, 892, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_59 :
    b6rq_01_odBoxOk 5
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_60 :
    b6rq_01_odBoxOk 5
      ⟨893, 894, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_61 :
    b6rq_01_odBoxOk 5
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_62 :
    b6rq_01_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_63 :
    b6rq_01_odBoxOk 5
      ⟨896, 897, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_64 :
    b6rq_01_odBoxOk 5
      ⟨897, 898, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_65 :
    b6rq_01_odBoxOk 5
      ⟨898, 899, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_66 :
    b6rq_01_odBoxOk 5
      ⟨899, 900, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_67 :
    b6rq_01_odBoxOk 5
      ⟨900, 901, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_68 :
    b6rq_01_odBoxOk 5
      ⟨901, 903, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_69 :
    b6rq_01_odBoxOk 5
      ⟨903, 905, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_70 :
    b6rq_01_odBoxOk 5
      ⟨905, 907, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_71 :
    b6rq_01_odBoxOk 5
      ⟨907, 909, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_72 :
    b6rq_01_odBoxOk 5
      ⟨909, 911, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_73 :
    b6rq_01_odBoxOk 5
      ⟨911, 913, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_74 :
    b6rq_01_odBoxOk 5
      ⟨913, 915, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_75 :
    b6rq_01_odBoxOk 5
      ⟨915, 917, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_76 :
    b6rq_01_odBoxOk 5
      ⟨917, 919, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_77 :
    b6rq_01_odBoxOk 5
      ⟨919, 921, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_78 :
    b6rq_01_odBoxOk 5
      ⟨921, 925, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_79 :
    b6rq_01_odBoxOk 5
      ⟨925, 929, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_80 :
    b6rq_01_odBoxOk 5
      ⟨929, 933, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_81 :
    b6rq_01_odBoxOk 5
      ⟨933, 937, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_82 :
    b6rq_01_odBoxOk 5
      ⟨937, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_83 :
    b6rq_01_odBoxOk 5
      ⟨941, 945, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_84 :
    b6rq_01_odBoxOk 5
      ⟨945, 949, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_85 :
    b6rq_01_odBoxOk 5
      ⟨949, 953, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_86 :
    b6rq_01_odBoxOk 5
      ⟨953, 957, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_87 :
    b6rq_01_odBoxOk 5
      ⟨957, 965, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_88 :
    b6rq_01_odBoxOk 5
      ⟨965, 973, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_89 :
    b6rq_01_odBoxOk 5
      ⟨973, 981, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_90 :
    b6rq_01_odBoxOk 5
      ⟨981, 989, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_91 :
    b6rq_01_odBoxOk 5
      ⟨989, 997, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_92 :
    b6rq_01_odBoxOk 5
      ⟨997, 1005, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_93 :
    b6rq_01_odBoxOk 5
      ⟨1005, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_94 :
    b6rq_01_odBoxOk 5
      ⟨1013, 1021, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_95 :
    b6rq_01_odBoxOk 5
      ⟨1021, 1029, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_96 :
    b6rq_01_odBoxOk 5
      ⟨1029, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_97 :
    b6rq_01_odBoxOk 5
      ⟨1045, 1061, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_98 :
    b6rq_01_odBoxOk 5
      ⟨1061, 1077, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_99 :
    b6rq_01_odBoxOk 5
      ⟨1077, 1093, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_100 :
    b6rq_01_odBoxOk 5
      ⟨1093, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_101 :
    b6rq_01_odBoxOk 5
      ⟨1109, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_102 :
    b6rq_01_odBoxOk 5
      ⟨1125, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_103 :
    b6rq_01_odBoxOk 5
      ⟨1141, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_104 :
    b6rq_01_odBoxOk 5
      ⟨1157, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_105 :
    b6rq_01_odBoxOk 5
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_106 :
    b6rq_01_odBoxOk 5
      ⟨1189, 1221, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_107 :
    b6rq_01_odBoxOk 5
      ⟨1221, 1253, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_108 :
    b6rq_01_odBoxOk 5
      ⟨1253, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_109 :
    b6rq_01_odBoxOk 5
      ⟨1285, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_110 :
    b6rq_01_odBoxOk 5
      ⟨1317, 1349, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_111 :
    b6rq_01_odBoxOk 5
      ⟨1349, 1381, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_112 :
    b6rq_01_odBoxOk 5
      ⟨1381, 1413, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_113 :
    b6rq_01_odBoxOk 5
      ⟨1413, 1445, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_114 :
    b6rq_01_odBoxOk 5
      ⟨1445, 1477, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_115 :
    b6rq_01_odBoxOk 5
      ⟨1477, 1509, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_116 :
    b6rq_01_odBoxOk 5
      ⟨1509, 1541, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_117 :
    b6rq_01_odBoxOk 5
      ⟨1541, 1573, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_118 :
    b6rq_01_odBoxOk 5
      ⟨1573, 1605, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_119 :
    b6rq_01_odBoxOk 5
      ⟨1605, 1637, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_120 :
    b6rq_01_odBoxOk 5
      ⟨1637, 1701, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_121 :
    b6rq_01_odBoxOk 5
      ⟨1701, 1765, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_122 :
    b6rq_01_odBoxOk 5
      ⟨1765, 1829, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_123 :
    b6rq_01_odBoxOk 5
      ⟨1829, 1893, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_124 :
    b6rq_01_odBoxOk 5
      ⟨1893, 1957, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_125 :
    b6rq_01_odBoxOk 5
      ⟨1957, 2021, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_126 :
    b6rq_01_odBoxOk 5
      ⟨2021, 2085, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_127 :
    b6rq_01_odBoxOk 5
      ⟨2085, 2149, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_128 :
    b6rq_01_odBoxOk 5
      ⟨2149, 2213, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_129 :
    b6rq_01_odBoxOk 5
      ⟨2213, 2277, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_130 :
    b6rq_01_odBoxOk 5
      ⟨2277, 2341, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_131 :
    b6rq_01_odBoxOk 5
      ⟨2341, 2405, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_132 :
    b6rq_01_odBoxOk 5
      ⟨2405, 2469, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_133 :
    b6rq_01_odBoxOk 5
      ⟨2469, 2533, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_134 :
    b6rq_01_odBoxOk 5
      ⟨2533, 2597, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_135 :
    b6rq_01_odBoxOk 5
      ⟨2597, 2661, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_136 :
    b6rq_01_odBoxOk 5
      ⟨2661, 2789, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_137 :
    b6rq_01_odBoxOk 5
      ⟨2789, 2917, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_138 :
    b6rq_01_odBoxOk 5
      ⟨2917, 3045, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_139 :
    b6rq_01_odBoxOk 5
      ⟨3045, 3173, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_140 :
    b6rq_01_odBoxOk 5
      ⟨3173, 3301, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_141 :
    b6rq_01_odBoxOk 5
      ⟨3301, 3429, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_142 :
    b6rq_01_odBoxOk 5
      ⟨3429, 3557, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_143 :
    b6rq_01_odBoxOk 5
      ⟨3557, 3685, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_144 :
    b6rq_01_odBoxOk 5
      ⟨3685, 3813, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_145 :
    b6rq_01_odBoxOk 5
      ⟨3813, 3941, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_146 :
    b6rq_01_odBoxOk 5
      ⟨3941, 4069, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_147 :
    b6rq_01_odBoxOk 5
      ⟨4069, 4197, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_148 :
    b6rq_01_odBoxOk 5
      ⟨4197, 4325, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_149 :
    b6rq_01_odBoxOk 5
      ⟨4325, 4453, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_150 :
    b6rq_01_odBoxOk 5
      ⟨4453, 4581, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_151 :
    b6rq_01_odBoxOk 5
      ⟨4581, 4837, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_152 :
    b6rq_01_odBoxOk 5
      ⟨4837, 5093, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_153 :
    b6rq_01_odBoxOk 5
      ⟨5093, 5349, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_154 :
    b6rq_01_odBoxOk 5
      ⟨5349, 5605, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_155 :
    b6rq_01_odBoxOk 5
      ⟨5605, 5861, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_156 :
    b6rq_01_odBoxOk 5
      ⟨5861, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_01_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_01_pPos b6rq_01_pNeg b6rq_01_pPosCol b6rq_01_pNegCol
      10340 10347 27920 27924 20000 5
      48 1
      893 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_01_pPos b6rq_01_pNeg b6rq_01_pPosCol b6rq_01_pNegCol
      10340 10347 27920 27924 20000 5
      48 1
      6 1 (b6rq_01_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_59 <|
  hr
private theorem b6rq_01_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_01_pPos b6rq_01_pNeg b6rq_01_pPosCol b6rq_01_pNegCol
      10340 10347 27920 27924 20000 5
      48 1
      1637 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_01_pPos b6rq_01_pNeg b6rq_01_pPosCol b6rq_01_pNegCol
      10340 10347 27920 27924 20000 5
      48 1
      893 128 (b6rq_01_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_119 <|
  hr
private theorem b6rq_01_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_01_pPos b6rq_01_pNeg b6rq_01_pPosCol b6rq_01_pNegCol
      10340 10347 27920 27924 20000 5
      48 1
      1637 128 b6rq_01_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_01_od5_156 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_01_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_01_pPos b6rq_01_pNeg b6rq_01_pPosCol b6rq_01_pNegCol
      10340 10347 27920 27924 20000 5
      48 1
      6 1 b6rq_01_od5_boxes = true :=
  b6rq_01_od5_ok_s0 <|
  b6rq_01_od5_ok_s1 <|
  b6rq_01_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
