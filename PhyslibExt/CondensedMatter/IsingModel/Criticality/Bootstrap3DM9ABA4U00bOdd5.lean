/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9ABA4U00bCore

/-!
# Mixed Odd Chunk 5 for `[0.5165,0.517]x[1.3735,1.374062]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9aba4u_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba4u_00b_od5_0 :
    m9aba4u_00b_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_1 :
    m9aba4u_00b_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_2 :
    m9aba4u_00b_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_3 :
    m9aba4u_00b_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_4 :
    m9aba4u_00b_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_5 :
    m9aba4u_00b_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_6 :
    m9aba4u_00b_odBoxOk 5
      ⟨200, 201, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_7 :
    m9aba4u_00b_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_8 :
    m9aba4u_00b_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_9 :
    m9aba4u_00b_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_10 :
    m9aba4u_00b_odBoxOk 5
      ⟨405, 406, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_11 :
    m9aba4u_00b_odBoxOk 5
      ⟨812, 813, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_12 :
    m9aba4u_00b_odBoxOk 5
      ⟨813, 814, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_13 :
    m9aba4u_00b_odBoxOk 5
      ⟨814, 815, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_14 :
    m9aba4u_00b_odBoxOk 5
      ⟨815, 816, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_15 :
    m9aba4u_00b_odBoxOk 5
      ⟨816, 817, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_16 :
    m9aba4u_00b_odBoxOk 5
      ⟨817, 818, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_17 :
    m9aba4u_00b_odBoxOk 5
      ⟨818, 819, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_18 :
    m9aba4u_00b_odBoxOk 5
      ⟨819, 820, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_19 :
    m9aba4u_00b_odBoxOk 5
      ⟨820, 821, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_20 :
    m9aba4u_00b_odBoxOk 5
      ⟨821, 822, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_21 :
    m9aba4u_00b_odBoxOk 5
      ⟨411, 412, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_22 :
    m9aba4u_00b_odBoxOk 5
      ⟨412, 413, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_23 :
    m9aba4u_00b_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_24 :
    m9aba4u_00b_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_25 :
    m9aba4u_00b_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_26 :
    m9aba4u_00b_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_27 :
    m9aba4u_00b_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_28 :
    m9aba4u_00b_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_29 :
    m9aba4u_00b_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_30 :
    m9aba4u_00b_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_31 :
    m9aba4u_00b_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_32 :
    m9aba4u_00b_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_33 :
    m9aba4u_00b_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_34 :
    m9aba4u_00b_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_35 :
    m9aba4u_00b_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_36 :
    m9aba4u_00b_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_37 :
    m9aba4u_00b_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_38 :
    m9aba4u_00b_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_39 :
    m9aba4u_00b_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_40 :
    m9aba4u_00b_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_41 :
    m9aba4u_00b_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_42 :
    m9aba4u_00b_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_43 :
    m9aba4u_00b_odBoxOk 5
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_44 :
    m9aba4u_00b_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_45 :
    m9aba4u_00b_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_46 :
    m9aba4u_00b_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_47 :
    m9aba4u_00b_odBoxOk 5
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_48 :
    m9aba4u_00b_odBoxOk 5
      ⟨438, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_49 :
    m9aba4u_00b_odBoxOk 5
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_50 :
    m9aba4u_00b_odBoxOk 5
      ⟨440, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_51 :
    m9aba4u_00b_odBoxOk 5
      ⟨441, 442, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_52 :
    m9aba4u_00b_odBoxOk 5
      ⟨442, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_53 :
    m9aba4u_00b_odBoxOk 5
      ⟨443, 444, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_54 :
    m9aba4u_00b_odBoxOk 5
      ⟨444, 445, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_55 :
    m9aba4u_00b_odBoxOk 5
      ⟨445, 446, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_56 :
    m9aba4u_00b_odBoxOk 5
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_57 :
    m9aba4u_00b_odBoxOk 5
      ⟨893, 894, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_58 :
    m9aba4u_00b_odBoxOk 5
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_59 :
    m9aba4u_00b_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_60 :
    m9aba4u_00b_odBoxOk 5
      ⟨896, 897, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_61 :
    m9aba4u_00b_odBoxOk 5
      ⟨897, 898, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_62 :
    m9aba4u_00b_odBoxOk 5
      ⟨898, 899, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_63 :
    m9aba4u_00b_odBoxOk 5
      ⟨899, 900, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_64 :
    m9aba4u_00b_odBoxOk 5
      ⟨900, 901, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_65 :
    m9aba4u_00b_odBoxOk 5
      ⟨901, 903, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_66 :
    m9aba4u_00b_odBoxOk 5
      ⟨903, 905, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_67 :
    m9aba4u_00b_odBoxOk 5
      ⟨905, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_68 :
    m9aba4u_00b_odBoxOk 5
      ⟨907, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_69 :
    m9aba4u_00b_odBoxOk 5
      ⟨909, 911, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_70 :
    m9aba4u_00b_odBoxOk 5
      ⟨911, 913, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_71 :
    m9aba4u_00b_odBoxOk 5
      ⟨913, 915, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_72 :
    m9aba4u_00b_odBoxOk 5
      ⟨915, 917, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_73 :
    m9aba4u_00b_odBoxOk 5
      ⟨917, 919, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_74 :
    m9aba4u_00b_odBoxOk 5
      ⟨919, 923, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_75 :
    m9aba4u_00b_odBoxOk 5
      ⟨923, 927, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_76 :
    m9aba4u_00b_odBoxOk 5
      ⟨927, 931, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_77 :
    m9aba4u_00b_odBoxOk 5
      ⟨931, 935, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_78 :
    m9aba4u_00b_odBoxOk 5
      ⟨935, 939, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_79 :
    m9aba4u_00b_odBoxOk 5
      ⟨939, 943, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_80 :
    m9aba4u_00b_odBoxOk 5
      ⟨943, 947, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_81 :
    m9aba4u_00b_odBoxOk 5
      ⟨947, 951, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_82 :
    m9aba4u_00b_odBoxOk 5
      ⟨951, 955, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_83 :
    m9aba4u_00b_odBoxOk 5
      ⟨955, 963, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_84 :
    m9aba4u_00b_odBoxOk 5
      ⟨963, 971, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_85 :
    m9aba4u_00b_odBoxOk 5
      ⟨971, 979, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_86 :
    m9aba4u_00b_odBoxOk 5
      ⟨979, 987, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_87 :
    m9aba4u_00b_odBoxOk 5
      ⟨987, 995, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_88 :
    m9aba4u_00b_odBoxOk 5
      ⟨995, 1003, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_89 :
    m9aba4u_00b_odBoxOk 5
      ⟨1003, 1011, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_90 :
    m9aba4u_00b_odBoxOk 5
      ⟨1011, 1019, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_91 :
    m9aba4u_00b_odBoxOk 5
      ⟨1019, 1027, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_92 :
    m9aba4u_00b_odBoxOk 5
      ⟨1027, 1043, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_93 :
    m9aba4u_00b_odBoxOk 5
      ⟨1043, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_94 :
    m9aba4u_00b_odBoxOk 5
      ⟨1059, 1075, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_95 :
    m9aba4u_00b_odBoxOk 5
      ⟨1075, 1091, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_96 :
    m9aba4u_00b_odBoxOk 5
      ⟨1091, 1107, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_97 :
    m9aba4u_00b_odBoxOk 5
      ⟨1107, 1123, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_98 :
    m9aba4u_00b_odBoxOk 5
      ⟨1123, 1139, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_99 :
    m9aba4u_00b_odBoxOk 5
      ⟨1139, 1155, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_100 :
    m9aba4u_00b_odBoxOk 5
      ⟨1155, 1171, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_101 :
    m9aba4u_00b_odBoxOk 5
      ⟨1171, 1187, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_102 :
    m9aba4u_00b_odBoxOk 5
      ⟨1187, 1203, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_103 :
    m9aba4u_00b_odBoxOk 5
      ⟨1203, 1219, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_104 :
    m9aba4u_00b_odBoxOk 5
      ⟨1219, 1251, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_105 :
    m9aba4u_00b_odBoxOk 5
      ⟨1251, 1283, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_106 :
    m9aba4u_00b_odBoxOk 5
      ⟨1283, 1315, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_107 :
    m9aba4u_00b_odBoxOk 5
      ⟨1315, 1347, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_108 :
    m9aba4u_00b_odBoxOk 5
      ⟨1347, 1379, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_109 :
    m9aba4u_00b_odBoxOk 5
      ⟨1379, 1411, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_110 :
    m9aba4u_00b_odBoxOk 5
      ⟨1411, 1443, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_111 :
    m9aba4u_00b_odBoxOk 5
      ⟨1443, 1475, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_112 :
    m9aba4u_00b_odBoxOk 5
      ⟨1475, 1507, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_113 :
    m9aba4u_00b_odBoxOk 5
      ⟨1507, 1539, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_114 :
    m9aba4u_00b_odBoxOk 5
      ⟨1539, 1571, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_115 :
    m9aba4u_00b_odBoxOk 5
      ⟨1571, 1603, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_116 :
    m9aba4u_00b_odBoxOk 5
      ⟨1603, 1635, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_117 :
    m9aba4u_00b_odBoxOk 5
      ⟨1635, 1667, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_118 :
    m9aba4u_00b_odBoxOk 5
      ⟨1667, 1699, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_119 :
    m9aba4u_00b_odBoxOk 5
      ⟨1699, 1731, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_120 :
    m9aba4u_00b_odBoxOk 5
      ⟨1731, 1763, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_121 :
    m9aba4u_00b_odBoxOk 5
      ⟨1763, 1795, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_122 :
    m9aba4u_00b_odBoxOk 5
      ⟨1795, 1827, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_123 :
    m9aba4u_00b_odBoxOk 5
      ⟨1827, 1859, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_124 :
    m9aba4u_00b_odBoxOk 5
      ⟨1859, 1891, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_125 :
    m9aba4u_00b_odBoxOk 5
      ⟨1891, 1955, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_126 :
    m9aba4u_00b_odBoxOk 5
      ⟨1955, 2019, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_127 :
    m9aba4u_00b_odBoxOk 5
      ⟨2019, 2083, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_128 :
    m9aba4u_00b_odBoxOk 5
      ⟨2083, 2147, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_129 :
    m9aba4u_00b_odBoxOk 5
      ⟨2147, 2211, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_130 :
    m9aba4u_00b_odBoxOk 5
      ⟨2211, 2275, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_131 :
    m9aba4u_00b_odBoxOk 5
      ⟨2275, 2339, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_132 :
    m9aba4u_00b_odBoxOk 5
      ⟨2339, 2403, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_133 :
    m9aba4u_00b_odBoxOk 5
      ⟨2403, 2467, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_134 :
    m9aba4u_00b_odBoxOk 5
      ⟨2467, 2531, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_135 :
    m9aba4u_00b_odBoxOk 5
      ⟨2531, 2595, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_136 :
    m9aba4u_00b_odBoxOk 5
      ⟨2595, 2659, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_137 :
    m9aba4u_00b_odBoxOk 5
      ⟨2659, 2723, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_138 :
    m9aba4u_00b_odBoxOk 5
      ⟨2723, 2787, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_139 :
    m9aba4u_00b_odBoxOk 5
      ⟨2787, 2851, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_140 :
    m9aba4u_00b_odBoxOk 5
      ⟨2851, 2979, 128, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_141 :
    m9aba4u_00b_odBoxOk 5
      ⟨2979, 3107, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_142 :
    m9aba4u_00b_odBoxOk 5
      ⟨3107, 3235, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_143 :
    m9aba4u_00b_odBoxOk 5
      ⟨3235, 3363, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_144 :
    m9aba4u_00b_odBoxOk 5
      ⟨3363, 3491, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_145 :
    m9aba4u_00b_odBoxOk 5
      ⟨3491, 3619, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_146 :
    m9aba4u_00b_odBoxOk 5
      ⟨3619, 3747, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_147 :
    m9aba4u_00b_odBoxOk 5
      ⟨3747, 3875, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_148 :
    m9aba4u_00b_odBoxOk 5
      ⟨3875, 4003, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_149 :
    m9aba4u_00b_odBoxOk 5
      ⟨4003, 4131, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_150 :
    m9aba4u_00b_odBoxOk 5
      ⟨4131, 4259, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_151 :
    m9aba4u_00b_odBoxOk 5
      ⟨4259, 4387, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_152 :
    m9aba4u_00b_odBoxOk 5
      ⟨4387, 4643, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_153 :
    m9aba4u_00b_odBoxOk 5
      ⟨4643, 4899, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_154 :
    m9aba4u_00b_odBoxOk 5
      ⟨4899, 5155, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_155 :
    m9aba4u_00b_odBoxOk 5
      ⟨5155, 5411, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_156 :
    m9aba4u_00b_odBoxOk 5
      ⟨5411, 5667, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_157 :
    m9aba4u_00b_odBoxOk 5
      ⟨11334, 11811, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_158 :
    m9aba4u_00b_odBoxOk 5
      ⟨11811, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 5
      48 1
      896 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 5
      48 1
      6 1 (m9aba4u_00b_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_59 <|
  hr
private theorem m9aba4u_00b_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 5
      48 1
      1731 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 5
      48 1
      896 128 (m9aba4u_00b_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_119 <|
  hr
private theorem m9aba4u_00b_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 5
      48 1
      1731 128 m9aba4u_00b_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od5_158 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba4u_00b_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 5
      48 1
      6 1 m9aba4u_00b_od5_boxes = true :=
  m9aba4u_00b_od5_ok_s0 <|
  m9aba4u_00b_od5_ok_s1 <|
  m9aba4u_00b_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
