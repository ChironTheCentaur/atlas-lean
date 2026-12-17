/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B03bCore

/-!
# Mixed Odd Chunk 5 for `[0.517875,0.51805]x[1.39875,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r3b_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3b_03b_od5_0 :
    b6r3b_03b_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_1 :
    b6r3b_03b_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_2 :
    b6r3b_03b_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_3 :
    b6r3b_03b_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_4 :
    b6r3b_03b_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_5 :
    b6r3b_03b_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_6 :
    b6r3b_03b_odBoxOk 5
      ⟨201, 202, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_7 :
    b6r3b_03b_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_8 :
    b6r3b_03b_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_9 :
    b6r3b_03b_odBoxOk 5
      ⟨406, 407, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_10 :
    b6r3b_03b_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_11 :
    b6r3b_03b_odBoxOk 5
      ⟨408, 409, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_12 :
    b6r3b_03b_odBoxOk 5
      ⟨409, 410, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_13 :
    b6r3b_03b_odBoxOk 5
      ⟨410, 411, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_14 :
    b6r3b_03b_odBoxOk 5
      ⟨411, 412, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_15 :
    b6r3b_03b_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_16 :
    b6r3b_03b_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_17 :
    b6r3b_03b_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_18 :
    b6r3b_03b_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_19 :
    b6r3b_03b_odBoxOk 5
      ⟨416, 417, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_20 :
    b6r3b_03b_odBoxOk 5
      ⟨417, 418, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_21 :
    b6r3b_03b_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_22 :
    b6r3b_03b_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_23 :
    b6r3b_03b_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_24 :
    b6r3b_03b_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_25 :
    b6r3b_03b_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_26 :
    b6r3b_03b_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_27 :
    b6r3b_03b_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_28 :
    b6r3b_03b_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_29 :
    b6r3b_03b_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_30 :
    b6r3b_03b_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_31 :
    b6r3b_03b_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_32 :
    b6r3b_03b_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_33 :
    b6r3b_03b_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_34 :
    b6r3b_03b_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_35 :
    b6r3b_03b_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_36 :
    b6r3b_03b_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_37 :
    b6r3b_03b_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_38 :
    b6r3b_03b_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_39 :
    b6r3b_03b_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_40 :
    b6r3b_03b_odBoxOk 5
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_41 :
    b6r3b_03b_odBoxOk 5
      ⟨438, 439, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_42 :
    b6r3b_03b_odBoxOk 5
      ⟨439, 440, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_43 :
    b6r3b_03b_odBoxOk 5
      ⟨440, 441, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_44 :
    b6r3b_03b_odBoxOk 5
      ⟨441, 442, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_45 :
    b6r3b_03b_odBoxOk 5
      ⟨884, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_46 :
    b6r3b_03b_odBoxOk 5
      ⟨885, 886, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_47 :
    b6r3b_03b_odBoxOk 5
      ⟨886, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_48 :
    b6r3b_03b_odBoxOk 5
      ⟨887, 888, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_49 :
    b6r3b_03b_odBoxOk 5
      ⟨888, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_50 :
    b6r3b_03b_odBoxOk 5
      ⟨889, 890, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_51 :
    b6r3b_03b_odBoxOk 5
      ⟨890, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_52 :
    b6r3b_03b_odBoxOk 5
      ⟨891, 892, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_53 :
    b6r3b_03b_odBoxOk 5
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_54 :
    b6r3b_03b_odBoxOk 5
      ⟨893, 895, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_55 :
    b6r3b_03b_odBoxOk 5
      ⟨895, 897, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_56 :
    b6r3b_03b_odBoxOk 5
      ⟨897, 899, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_57 :
    b6r3b_03b_odBoxOk 5
      ⟨899, 901, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_58 :
    b6r3b_03b_odBoxOk 5
      ⟨901, 903, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_59 :
    b6r3b_03b_odBoxOk 5
      ⟨903, 905, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_60 :
    b6r3b_03b_odBoxOk 5
      ⟨905, 907, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_61 :
    b6r3b_03b_odBoxOk 5
      ⟨907, 909, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_62 :
    b6r3b_03b_odBoxOk 5
      ⟨909, 911, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_63 :
    b6r3b_03b_odBoxOk 5
      ⟨911, 915, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_64 :
    b6r3b_03b_odBoxOk 5
      ⟨915, 919, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_65 :
    b6r3b_03b_odBoxOk 5
      ⟨919, 923, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_66 :
    b6r3b_03b_odBoxOk 5
      ⟨923, 927, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_67 :
    b6r3b_03b_odBoxOk 5
      ⟨927, 931, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_68 :
    b6r3b_03b_odBoxOk 5
      ⟨931, 935, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_69 :
    b6r3b_03b_odBoxOk 5
      ⟨935, 939, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_70 :
    b6r3b_03b_odBoxOk 5
      ⟨939, 947, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_71 :
    b6r3b_03b_odBoxOk 5
      ⟨947, 955, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_72 :
    b6r3b_03b_odBoxOk 5
      ⟨955, 963, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_73 :
    b6r3b_03b_odBoxOk 5
      ⟨963, 971, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_74 :
    b6r3b_03b_odBoxOk 5
      ⟨971, 979, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_75 :
    b6r3b_03b_odBoxOk 5
      ⟨979, 987, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_76 :
    b6r3b_03b_odBoxOk 5
      ⟨987, 995, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_77 :
    b6r3b_03b_odBoxOk 5
      ⟨995, 1003, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_78 :
    b6r3b_03b_odBoxOk 5
      ⟨1003, 1019, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_79 :
    b6r3b_03b_odBoxOk 5
      ⟨1019, 1035, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_80 :
    b6r3b_03b_odBoxOk 5
      ⟨1035, 1051, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_81 :
    b6r3b_03b_odBoxOk 5
      ⟨1051, 1067, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_82 :
    b6r3b_03b_odBoxOk 5
      ⟨1067, 1083, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_83 :
    b6r3b_03b_odBoxOk 5
      ⟨1083, 1099, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_84 :
    b6r3b_03b_odBoxOk 5
      ⟨1099, 1115, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_85 :
    b6r3b_03b_odBoxOk 5
      ⟨1115, 1131, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_86 :
    b6r3b_03b_odBoxOk 5
      ⟨1131, 1147, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_87 :
    b6r3b_03b_odBoxOk 5
      ⟨1147, 1163, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_88 :
    b6r3b_03b_odBoxOk 5
      ⟨1163, 1195, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_89 :
    b6r3b_03b_odBoxOk 5
      ⟨1195, 1227, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_90 :
    b6r3b_03b_odBoxOk 5
      ⟨1227, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_91 :
    b6r3b_03b_odBoxOk 5
      ⟨1259, 1291, 128, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_92 :
    b6r3b_03b_odBoxOk 5
      ⟨1291, 1323, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_93 :
    b6r3b_03b_odBoxOk 5
      ⟨1323, 1355, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_94 :
    b6r3b_03b_odBoxOk 5
      ⟨1355, 1387, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_95 :
    b6r3b_03b_odBoxOk 5
      ⟨1387, 1419, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_96 :
    b6r3b_03b_odBoxOk 5
      ⟨1419, 1451, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_97 :
    b6r3b_03b_odBoxOk 5
      ⟨1451, 1483, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_98 :
    b6r3b_03b_odBoxOk 5
      ⟨1483, 1515, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_99 :
    b6r3b_03b_odBoxOk 5
      ⟨1515, 1547, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_100 :
    b6r3b_03b_odBoxOk 5
      ⟨1547, 1579, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_101 :
    b6r3b_03b_odBoxOk 5
      ⟨1579, 1611, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_102 :
    b6r3b_03b_odBoxOk 5
      ⟨1611, 1675, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_103 :
    b6r3b_03b_odBoxOk 5
      ⟨1675, 1739, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_104 :
    b6r3b_03b_odBoxOk 5
      ⟨1739, 1803, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_105 :
    b6r3b_03b_odBoxOk 5
      ⟨1803, 1867, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_106 :
    b6r3b_03b_odBoxOk 5
      ⟨1867, 1931, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_107 :
    b6r3b_03b_odBoxOk 5
      ⟨1931, 1995, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_108 :
    b6r3b_03b_odBoxOk 5
      ⟨1995, 2059, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_109 :
    b6r3b_03b_odBoxOk 5
      ⟨2059, 2123, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_110 :
    b6r3b_03b_odBoxOk 5
      ⟨2123, 2187, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_111 :
    b6r3b_03b_odBoxOk 5
      ⟨2187, 2251, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_112 :
    b6r3b_03b_odBoxOk 5
      ⟨2251, 2315, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_113 :
    b6r3b_03b_odBoxOk 5
      ⟨2315, 2379, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_114 :
    b6r3b_03b_odBoxOk 5
      ⟨2379, 2443, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_115 :
    b6r3b_03b_odBoxOk 5
      ⟨2443, 2507, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_116 :
    b6r3b_03b_odBoxOk 5
      ⟨2507, 2571, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_117 :
    b6r3b_03b_odBoxOk 5
      ⟨2571, 2699, 128, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_118 :
    b6r3b_03b_odBoxOk 5
      ⟨2699, 2827, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_119 :
    b6r3b_03b_odBoxOk 5
      ⟨2827, 2955, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_120 :
    b6r3b_03b_odBoxOk 5
      ⟨2955, 3083, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_121 :
    b6r3b_03b_odBoxOk 5
      ⟨3083, 3211, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_122 :
    b6r3b_03b_odBoxOk 5
      ⟨3211, 3339, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_123 :
    b6r3b_03b_odBoxOk 5
      ⟨3339, 3467, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_124 :
    b6r3b_03b_odBoxOk 5
      ⟨3467, 3595, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_125 :
    b6r3b_03b_odBoxOk 5
      ⟨3595, 3723, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_126 :
    b6r3b_03b_odBoxOk 5
      ⟨3723, 3851, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_127 :
    b6r3b_03b_odBoxOk 5
      ⟨3851, 3979, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_128 :
    b6r3b_03b_odBoxOk 5
      ⟨3979, 4235, 128, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_129 :
    b6r3b_03b_odBoxOk 5
      ⟨4235, 4491, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_130 :
    b6r3b_03b_odBoxOk 5
      ⟨4491, 4747, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_131 :
    b6r3b_03b_odBoxOk 5
      ⟨4747, 5003, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_132 :
    b6r3b_03b_odBoxOk 5
      ⟨5003, 5259, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_133 :
    b6r3b_03b_odBoxOk 5
      ⟨5259, 5515, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_134 :
    b6r3b_03b_odBoxOk 5
      ⟨5515, 5771, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_135 :
    b6r3b_03b_odBoxOk 5
      ⟨5771, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03b_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03b_pPos b6r3b_03b_pNeg b6r3b_03b_pPosCol b6r3b_03b_pNegCol
      20715 20722 55950 55960 40000 5
      48 1
      905 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03b_pPos b6r3b_03b_pNeg b6r3b_03b_pPosCol b6r3b_03b_pNegCol
      20715 20722 55950 55960 40000 5
      48 1
      6 1 (b6r3b_03b_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_59 <|
  hr
private theorem b6r3b_03b_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03b_pPos b6r3b_03b_pNeg b6r3b_03b_pPosCol b6r3b_03b_pNegCol
      20715 20722 55950 55960 40000 5
      48 1
      2955 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03b_pPos b6r3b_03b_pNeg b6r3b_03b_pPosCol b6r3b_03b_pNegCol
      20715 20722 55950 55960 40000 5
      48 1
      905 128 (b6r3b_03b_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_119 <|
  hr
private theorem b6r3b_03b_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03b_pPos b6r3b_03b_pNeg b6r3b_03b_pPosCol b6r3b_03b_pNegCol
      20715 20722 55950 55960 40000 5
      48 1
      2955 128 b6r3b_03b_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03b_od5_135 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3b_03b_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03b_pPos b6r3b_03b_pNeg b6r3b_03b_pPosCol b6r3b_03b_pNegCol
      20715 20722 55950 55960 40000 5
      48 1
      6 1 b6r3b_03b_od5_boxes = true :=
  b6r3b_03b_od5_ok_s0 <|
  b6r3b_03b_od5_ok_s1 <|
  b6r3b_03b_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
