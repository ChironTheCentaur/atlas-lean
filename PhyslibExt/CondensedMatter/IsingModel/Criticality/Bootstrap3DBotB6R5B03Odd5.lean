/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5B03Core

/-!
# Mixed Odd Chunk 5 for `[0.51805,0.5184]x[1.3996,1.3998]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r5b_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5b_03_od5_0 :
    b6r5b_03_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_1 :
    b6r5b_03_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_2 :
    b6r5b_03_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_3 :
    b6r5b_03_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_4 :
    b6r5b_03_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_5 :
    b6r5b_03_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_6 :
    b6r5b_03_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_7 :
    b6r5b_03_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_8 :
    b6r5b_03_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_9 :
    b6r5b_03_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_10 :
    b6r5b_03_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_11 :
    b6r5b_03_odBoxOk 5
      ⟨408, 409, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_12 :
    b6r5b_03_odBoxOk 5
      ⟨818, 819, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_13 :
    b6r5b_03_odBoxOk 5
      ⟨819, 820, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_14 :
    b6r5b_03_odBoxOk 5
      ⟨820, 821, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_15 :
    b6r5b_03_odBoxOk 5
      ⟨821, 822, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_16 :
    b6r5b_03_odBoxOk 5
      ⟨822, 823, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_17 :
    b6r5b_03_odBoxOk 5
      ⟨823, 824, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_18 :
    b6r5b_03_odBoxOk 5
      ⟨824, 825, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_19 :
    b6r5b_03_odBoxOk 5
      ⟨825, 826, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_20 :
    b6r5b_03_odBoxOk 5
      ⟨826, 827, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_21 :
    b6r5b_03_odBoxOk 5
      ⟨827, 828, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_22 :
    b6r5b_03_odBoxOk 5
      ⟨828, 829, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_23 :
    b6r5b_03_odBoxOk 5
      ⟨829, 830, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_24 :
    b6r5b_03_odBoxOk 5
      ⟨415, 416, 64, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_25 :
    b6r5b_03_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_26 :
    b6r5b_03_odBoxOk 5
      ⟨833, 834, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_27 :
    b6r5b_03_odBoxOk 5
      ⟨834, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_28 :
    b6r5b_03_odBoxOk 5
      ⟨835, 836, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_29 :
    b6r5b_03_odBoxOk 5
      ⟨418, 419, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_30 :
    b6r5b_03_odBoxOk 5
      ⟨419, 420, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_31 :
    b6r5b_03_odBoxOk 5
      ⟨420, 421, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_32 :
    b6r5b_03_odBoxOk 5
      ⟨421, 422, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_33 :
    b6r5b_03_odBoxOk 5
      ⟨422, 423, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_34 :
    b6r5b_03_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_35 :
    b6r5b_03_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_36 :
    b6r5b_03_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_37 :
    b6r5b_03_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_38 :
    b6r5b_03_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_39 :
    b6r5b_03_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_40 :
    b6r5b_03_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_41 :
    b6r5b_03_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_42 :
    b6r5b_03_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_43 :
    b6r5b_03_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_44 :
    b6r5b_03_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_45 :
    b6r5b_03_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_46 :
    b6r5b_03_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_47 :
    b6r5b_03_odBoxOk 5
      ⟨436, 437, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_48 :
    b6r5b_03_odBoxOk 5
      ⟨437, 438, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_49 :
    b6r5b_03_odBoxOk 5
      ⟨438, 439, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_50 :
    b6r5b_03_odBoxOk 5
      ⟨878, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_51 :
    b6r5b_03_odBoxOk 5
      ⟨879, 880, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_52 :
    b6r5b_03_odBoxOk 5
      ⟨880, 881, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_53 :
    b6r5b_03_odBoxOk 5
      ⟨881, 882, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_54 :
    b6r5b_03_odBoxOk 5
      ⟨882, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_55 :
    b6r5b_03_odBoxOk 5
      ⟨883, 884, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_56 :
    b6r5b_03_odBoxOk 5
      ⟨884, 885, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_57 :
    b6r5b_03_odBoxOk 5
      ⟨885, 886, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_58 :
    b6r5b_03_odBoxOk 5
      ⟨886, 887, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_59 :
    b6r5b_03_odBoxOk 5
      ⟨887, 888, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_60 :
    b6r5b_03_odBoxOk 5
      ⟨888, 889, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_61 :
    b6r5b_03_odBoxOk 5
      ⟨1778, 1779, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_62 :
    b6r5b_03_odBoxOk 5
      ⟨1779, 1780, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_63 :
    b6r5b_03_odBoxOk 5
      ⟨1780, 1781, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_64 :
    b6r5b_03_odBoxOk 5
      ⟨1781, 1782, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_65 :
    b6r5b_03_odBoxOk 5
      ⟨1782, 1783, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_66 :
    b6r5b_03_odBoxOk 5
      ⟨1783, 1784, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_67 :
    b6r5b_03_odBoxOk 5
      ⟨892, 893, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_68 :
    b6r5b_03_odBoxOk 5
      ⟨893, 894, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_69 :
    b6r5b_03_odBoxOk 5
      ⟨894, 895, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_70 :
    b6r5b_03_odBoxOk 5
      ⟨895, 896, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_71 :
    b6r5b_03_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_72 :
    b6r5b_03_odBoxOk 5
      ⟨897, 898, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_73 :
    b6r5b_03_odBoxOk 5
      ⟨898, 899, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_74 :
    b6r5b_03_odBoxOk 5
      ⟨899, 901, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_75 :
    b6r5b_03_odBoxOk 5
      ⟨901, 903, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_76 :
    b6r5b_03_odBoxOk 5
      ⟨903, 905, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_77 :
    b6r5b_03_odBoxOk 5
      ⟨905, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_78 :
    b6r5b_03_odBoxOk 5
      ⟨907, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_79 :
    b6r5b_03_odBoxOk 5
      ⟨909, 911, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_80 :
    b6r5b_03_odBoxOk 5
      ⟨911, 913, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_81 :
    b6r5b_03_odBoxOk 5
      ⟨913, 917, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_82 :
    b6r5b_03_odBoxOk 5
      ⟨917, 921, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_83 :
    b6r5b_03_odBoxOk 5
      ⟨921, 925, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_84 :
    b6r5b_03_odBoxOk 5
      ⟨925, 929, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_85 :
    b6r5b_03_odBoxOk 5
      ⟨929, 933, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_86 :
    b6r5b_03_odBoxOk 5
      ⟨933, 937, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_87 :
    b6r5b_03_odBoxOk 5
      ⟨937, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_88 :
    b6r5b_03_odBoxOk 5
      ⟨941, 949, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_89 :
    b6r5b_03_odBoxOk 5
      ⟨949, 957, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_90 :
    b6r5b_03_odBoxOk 5
      ⟨957, 965, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_91 :
    b6r5b_03_odBoxOk 5
      ⟨965, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_92 :
    b6r5b_03_odBoxOk 5
      ⟨973, 981, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_93 :
    b6r5b_03_odBoxOk 5
      ⟨981, 989, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_94 :
    b6r5b_03_odBoxOk 5
      ⟨989, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_95 :
    b6r5b_03_odBoxOk 5
      ⟨997, 1005, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_96 :
    b6r5b_03_odBoxOk 5
      ⟨1005, 1021, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_97 :
    b6r5b_03_odBoxOk 5
      ⟨1021, 1037, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_98 :
    b6r5b_03_odBoxOk 5
      ⟨1037, 1053, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_99 :
    b6r5b_03_odBoxOk 5
      ⟨1053, 1069, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_100 :
    b6r5b_03_odBoxOk 5
      ⟨1069, 1085, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_101 :
    b6r5b_03_odBoxOk 5
      ⟨1085, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_102 :
    b6r5b_03_odBoxOk 5
      ⟨1101, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_103 :
    b6r5b_03_odBoxOk 5
      ⟨1117, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_104 :
    b6r5b_03_odBoxOk 5
      ⟨1133, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_105 :
    b6r5b_03_odBoxOk 5
      ⟨1149, 1165, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_106 :
    b6r5b_03_odBoxOk 5
      ⟨1165, 1197, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_107 :
    b6r5b_03_odBoxOk 5
      ⟨1197, 1229, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_108 :
    b6r5b_03_odBoxOk 5
      ⟨1229, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_109 :
    b6r5b_03_odBoxOk 5
      ⟨1261, 1293, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_110 :
    b6r5b_03_odBoxOk 5
      ⟨1293, 1325, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_111 :
    b6r5b_03_odBoxOk 5
      ⟨1325, 1357, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_112 :
    b6r5b_03_odBoxOk 5
      ⟨1357, 1389, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_113 :
    b6r5b_03_odBoxOk 5
      ⟨1389, 1421, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_114 :
    b6r5b_03_odBoxOk 5
      ⟨1421, 1453, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_115 :
    b6r5b_03_odBoxOk 5
      ⟨1453, 1485, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_116 :
    b6r5b_03_odBoxOk 5
      ⟨1485, 1517, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_117 :
    b6r5b_03_odBoxOk 5
      ⟨1517, 1549, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_118 :
    b6r5b_03_odBoxOk 5
      ⟨1549, 1581, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_119 :
    b6r5b_03_odBoxOk 5
      ⟨1581, 1613, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_120 :
    b6r5b_03_odBoxOk 5
      ⟨1613, 1677, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_121 :
    b6r5b_03_odBoxOk 5
      ⟨1677, 1741, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_122 :
    b6r5b_03_odBoxOk 5
      ⟨1741, 1805, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_123 :
    b6r5b_03_odBoxOk 5
      ⟨1805, 1869, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_124 :
    b6r5b_03_odBoxOk 5
      ⟨1869, 1933, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_125 :
    b6r5b_03_odBoxOk 5
      ⟨1933, 1997, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_126 :
    b6r5b_03_odBoxOk 5
      ⟨1997, 2061, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_127 :
    b6r5b_03_odBoxOk 5
      ⟨2061, 2125, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_128 :
    b6r5b_03_odBoxOk 5
      ⟨2125, 2189, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_129 :
    b6r5b_03_odBoxOk 5
      ⟨2189, 2253, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_130 :
    b6r5b_03_odBoxOk 5
      ⟨2253, 2317, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_131 :
    b6r5b_03_odBoxOk 5
      ⟨2317, 2381, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_132 :
    b6r5b_03_odBoxOk 5
      ⟨2381, 2445, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_133 :
    b6r5b_03_odBoxOk 5
      ⟨2445, 2509, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_134 :
    b6r5b_03_odBoxOk 5
      ⟨2509, 2573, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_135 :
    b6r5b_03_odBoxOk 5
      ⟨2573, 2701, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_136 :
    b6r5b_03_odBoxOk 5
      ⟨2701, 2829, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_137 :
    b6r5b_03_odBoxOk 5
      ⟨2829, 2957, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_138 :
    b6r5b_03_odBoxOk 5
      ⟨2957, 3085, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_139 :
    b6r5b_03_odBoxOk 5
      ⟨3085, 3213, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_140 :
    b6r5b_03_odBoxOk 5
      ⟨3213, 3341, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_141 :
    b6r5b_03_odBoxOk 5
      ⟨3341, 3469, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_142 :
    b6r5b_03_odBoxOk 5
      ⟨3469, 3597, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_143 :
    b6r5b_03_odBoxOk 5
      ⟨3597, 3725, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_144 :
    b6r5b_03_odBoxOk 5
      ⟨3725, 3853, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_145 :
    b6r5b_03_odBoxOk 5
      ⟨3853, 3981, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_146 :
    b6r5b_03_odBoxOk 5
      ⟨3981, 4237, 128, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_147 :
    b6r5b_03_odBoxOk 5
      ⟨4237, 4493, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_148 :
    b6r5b_03_odBoxOk 5
      ⟨4493, 4749, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_149 :
    b6r5b_03_odBoxOk 5
      ⟨4749, 5005, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_150 :
    b6r5b_03_odBoxOk 5
      ⟨5005, 5261, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_151 :
    b6r5b_03_odBoxOk 5
      ⟨5261, 5517, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_152 :
    b6r5b_03_odBoxOk 5
      ⟨5517, 5773, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_153 :
    b6r5b_03_odBoxOk 5
      ⟨5773, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_03_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_03_pPos b6r5b_03_pNeg b6r5b_03_pPosCol b6r5b_03_pNegCol
      10361 10368 27992 27996 20000 5
      48 1
      888 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_03_pPos b6r5b_03_pNeg b6r5b_03_pPosCol b6r5b_03_pNegCol
      10361 10368 27992 27996 20000 5
      48 1
      6 1 (b6r5b_03_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_59 <|
  hr
private theorem b6r5b_03_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_03_pPos b6r5b_03_pNeg b6r5b_03_pPosCol b6r5b_03_pNegCol
      10361 10368 27992 27996 20000 5
      48 1
      1613 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_03_pPos b6r5b_03_pNeg b6r5b_03_pPosCol b6r5b_03_pNegCol
      10361 10368 27992 27996 20000 5
      48 1
      888 128 (b6r5b_03_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_119 <|
  hr
private theorem b6r5b_03_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_03_pPos b6r5b_03_pNeg b6r5b_03_pPosCol b6r5b_03_pNegCol
      10361 10368 27992 27996 20000 5
      48 1
      1613 128 b6r5b_03_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_03_od5_153 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5b_03_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_03_pPos b6r5b_03_pNeg b6r5b_03_pPosCol b6r5b_03_pNegCol
      10361 10368 27992 27996 20000 5
      48 1
      6 1 b6r5b_03_od5_boxes = true :=
  b6r5b_03_od5_ok_s0 <|
  b6r5b_03_od5_ok_s1 <|
  b6r5b_03_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
