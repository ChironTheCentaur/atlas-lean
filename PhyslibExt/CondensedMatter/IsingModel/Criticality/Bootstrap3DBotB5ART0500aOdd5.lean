/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500aCore

/-!
# Mixed Odd Chunk 5 for `[0.5177,0.5184]x[1.382083,1.382792]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b5art5_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00a_od5_0 :
    b5art5_00a_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_1 :
    b5art5_00a_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_2 :
    b5art5_00a_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_3 :
    b5art5_00a_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_4 :
    b5art5_00a_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_5 :
    b5art5_00a_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_6 :
    b5art5_00a_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_7 :
    b5art5_00a_odBoxOk 5
      ⟨201, 202, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_8 :
    b5art5_00a_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_9 :
    b5art5_00a_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_10 :
    b5art5_00a_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_11 :
    b5art5_00a_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_12 :
    b5art5_00a_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_13 :
    b5art5_00a_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_14 :
    b5art5_00a_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_15 :
    b5art5_00a_odBoxOk 5
      ⟨411, 412, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_16 :
    b5art5_00a_odBoxOk 5
      ⟨412, 413, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_17 :
    b5art5_00a_odBoxOk 5
      ⟨413, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_18 :
    b5art5_00a_odBoxOk 5
      ⟨415, 417, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_19 :
    b5art5_00a_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_20 :
    b5art5_00a_odBoxOk 5
      ⟨209, 210, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_21 :
    b5art5_00a_odBoxOk 5
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_22 :
    b5art5_00a_odBoxOk 5
      ⟨211, 212, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_23 :
    b5art5_00a_odBoxOk 5
      ⟨212, 213, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_24 :
    b5art5_00a_odBoxOk 5
      ⟨213, 214, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_25 :
    b5art5_00a_odBoxOk 5
      ⟨214, 215, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_26 :
    b5art5_00a_odBoxOk 5
      ⟨215, 216, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_27 :
    b5art5_00a_odBoxOk 5
      ⟨216, 217, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_28 :
    b5art5_00a_odBoxOk 5
      ⟨217, 218, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_29 :
    b5art5_00a_odBoxOk 5
      ⟨218, 219, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_30 :
    b5art5_00a_odBoxOk 5
      ⟨219, 220, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_31 :
    b5art5_00a_odBoxOk 5
      ⟨220, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_32 :
    b5art5_00a_odBoxOk 5
      ⟨221, 222, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_33 :
    b5art5_00a_odBoxOk 5
      ⟨444, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_34 :
    b5art5_00a_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_35 :
    b5art5_00a_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_36 :
    b5art5_00a_odBoxOk 5
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_37 :
    b5art5_00a_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_38 :
    b5art5_00a_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_39 :
    b5art5_00a_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_40 :
    b5art5_00a_odBoxOk 5
      ⟨451, 452, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_41 :
    b5art5_00a_odBoxOk 5
      ⟨452, 453, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_42 :
    b5art5_00a_odBoxOk 5
      ⟨906, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_43 :
    b5art5_00a_odBoxOk 5
      ⟨907, 908, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_44 :
    b5art5_00a_odBoxOk 5
      ⟨908, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_45 :
    b5art5_00a_odBoxOk 5
      ⟨909, 910, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_46 :
    b5art5_00a_odBoxOk 5
      ⟨910, 911, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_47 :
    b5art5_00a_odBoxOk 5
      ⟨911, 912, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_48 :
    b5art5_00a_odBoxOk 5
      ⟨912, 913, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_49 :
    b5art5_00a_odBoxOk 5
      ⟨913, 914, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_50 :
    b5art5_00a_odBoxOk 5
      ⟨914, 915, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_51 :
    b5art5_00a_odBoxOk 5
      ⟨915, 916, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_52 :
    b5art5_00a_odBoxOk 5
      ⟨916, 917, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_53 :
    b5art5_00a_odBoxOk 5
      ⟨917, 918, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_54 :
    b5art5_00a_odBoxOk 5
      ⟨459, 460, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_55 :
    b5art5_00a_odBoxOk 5
      ⟨460, 461, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_56 :
    b5art5_00a_odBoxOk 5
      ⟨461, 462, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_57 :
    b5art5_00a_odBoxOk 5
      ⟨462, 463, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_58 :
    b5art5_00a_odBoxOk 5
      ⟨463, 464, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_59 :
    b5art5_00a_odBoxOk 5
      ⟨464, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_60 :
    b5art5_00a_odBoxOk 5
      ⟨465, 467, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_61 :
    b5art5_00a_odBoxOk 5
      ⟨467, 469, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_62 :
    b5art5_00a_odBoxOk 5
      ⟨469, 471, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_63 :
    b5art5_00a_odBoxOk 5
      ⟨471, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_64 :
    b5art5_00a_odBoxOk 5
      ⟨473, 475, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_65 :
    b5art5_00a_odBoxOk 5
      ⟨475, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_66 :
    b5art5_00a_odBoxOk 5
      ⟨477, 479, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_67 :
    b5art5_00a_odBoxOk 5
      ⟨479, 483, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_68 :
    b5art5_00a_odBoxOk 5
      ⟨483, 487, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_69 :
    b5art5_00a_odBoxOk 5
      ⟨487, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_70 :
    b5art5_00a_odBoxOk 5
      ⟨491, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_71 :
    b5art5_00a_odBoxOk 5
      ⟨495, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_72 :
    b5art5_00a_odBoxOk 5
      ⟨499, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_73 :
    b5art5_00a_odBoxOk 5
      ⟨503, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_74 :
    b5art5_00a_odBoxOk 5
      ⟨507, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_75 :
    b5art5_00a_odBoxOk 5
      ⟨511, 519, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_76 :
    b5art5_00a_odBoxOk 5
      ⟨519, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_77 :
    b5art5_00a_odBoxOk 5
      ⟨527, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_78 :
    b5art5_00a_odBoxOk 5
      ⟨535, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_79 :
    b5art5_00a_odBoxOk 5
      ⟨543, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_80 :
    b5art5_00a_odBoxOk 5
      ⟨551, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_81 :
    b5art5_00a_odBoxOk 5
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_82 :
    b5art5_00a_odBoxOk 5
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_83 :
    b5art5_00a_odBoxOk 5
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_84 :
    b5art5_00a_odBoxOk 5
      ⟨583, 591, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_85 :
    b5art5_00a_odBoxOk 5
      ⟨591, 607, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_86 :
    b5art5_00a_odBoxOk 5
      ⟨607, 623, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_87 :
    b5art5_00a_odBoxOk 5
      ⟨623, 639, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_88 :
    b5art5_00a_odBoxOk 5
      ⟨639, 655, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_89 :
    b5art5_00a_odBoxOk 5
      ⟨655, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_90 :
    b5art5_00a_odBoxOk 5
      ⟨671, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_91 :
    b5art5_00a_odBoxOk 5
      ⟨687, 703, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_92 :
    b5art5_00a_odBoxOk 5
      ⟨703, 719, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_93 :
    b5art5_00a_odBoxOk 5
      ⟨719, 735, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_94 :
    b5art5_00a_odBoxOk 5
      ⟨735, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_95 :
    b5art5_00a_odBoxOk 5
      ⟨751, 767, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_96 :
    b5art5_00a_odBoxOk 5
      ⟨767, 783, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_97 :
    b5art5_00a_odBoxOk 5
      ⟨783, 799, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_98 :
    b5art5_00a_odBoxOk 5
      ⟨799, 815, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_99 :
    b5art5_00a_odBoxOk 5
      ⟨815, 831, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_100 :
    b5art5_00a_odBoxOk 5
      ⟨831, 863, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_101 :
    b5art5_00a_odBoxOk 5
      ⟨863, 895, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_102 :
    b5art5_00a_odBoxOk 5
      ⟨895, 927, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_103 :
    b5art5_00a_odBoxOk 5
      ⟨927, 959, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_104 :
    b5art5_00a_odBoxOk 5
      ⟨959, 991, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_105 :
    b5art5_00a_odBoxOk 5
      ⟨991, 1023, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_106 :
    b5art5_00a_odBoxOk 5
      ⟨1023, 1055, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_107 :
    b5art5_00a_odBoxOk 5
      ⟨1055, 1087, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_108 :
    b5art5_00a_odBoxOk 5
      ⟨1087, 1119, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_109 :
    b5art5_00a_odBoxOk 5
      ⟨1119, 1151, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_110 :
    b5art5_00a_odBoxOk 5
      ⟨1151, 1183, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_111 :
    b5art5_00a_odBoxOk 5
      ⟨1183, 1247, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_112 :
    b5art5_00a_odBoxOk 5
      ⟨1247, 1311, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_113 :
    b5art5_00a_odBoxOk 5
      ⟨1311, 1375, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_114 :
    b5art5_00a_odBoxOk 5
      ⟨1375, 1439, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_115 :
    b5art5_00a_odBoxOk 5
      ⟨1439, 1503, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_116 :
    b5art5_00a_odBoxOk 5
      ⟨1503, 1567, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_117 :
    b5art5_00a_odBoxOk 5
      ⟨1567, 1631, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_118 :
    b5art5_00a_odBoxOk 5
      ⟨1631, 1759, 64, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_119 :
    b5art5_00a_odBoxOk 5
      ⟨1759, 1887, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_120 :
    b5art5_00a_odBoxOk 5
      ⟨1887, 2015, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_121 :
    b5art5_00a_odBoxOk 5
      ⟨2015, 2143, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_122 :
    b5art5_00a_odBoxOk 5
      ⟨2143, 2271, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_123 :
    b5art5_00a_odBoxOk 5
      ⟨2271, 2399, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_124 :
    b5art5_00a_odBoxOk 5
      ⟨2399, 2527, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_125 :
    b5art5_00a_odBoxOk 5
      ⟨2527, 2783, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_126 :
    b5art5_00a_odBoxOk 5
      ⟨2783, 3039, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_127 :
    b5art5_00a_odBoxOk 5
      ⟨3039, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00a_pPos b5art5_00a_pNeg b5art5_00a_pPosCol b5art5_00a_pNegCol
      62124 62208 165850 165935 120000 5
      48 1
      465 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00a_pPos b5art5_00a_pNeg b5art5_00a_pPosCol b5art5_00a_pNegCol
      62124 62208 165850 165935 120000 5
      48 1
      6 1 (b5art5_00a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_59 <|
  hr
private theorem b5art5_00a_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00a_pPos b5art5_00a_pNeg b5art5_00a_pPosCol b5art5_00a_pNegCol
      62124 62208 165850 165935 120000 5
      48 1
      1887 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00a_pPos b5art5_00a_pNeg b5art5_00a_pPosCol b5art5_00a_pNegCol
      62124 62208 165850 165935 120000 5
      48 1
      465 64 (b5art5_00a_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_119 <|
  hr
private theorem b5art5_00a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00a_pPos b5art5_00a_pNeg b5art5_00a_pPosCol b5art5_00a_pNegCol
      62124 62208 165850 165935 120000 5
      48 1
      1887 64 b5art5_00a_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od5_127 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5art5_00a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00a_pPos b5art5_00a_pNeg b5art5_00a_pPosCol b5art5_00a_pNegCol
      62124 62208 165850 165935 120000 5
      48 1
      6 1 b5art5_00a_od5_boxes = true :=
  b5art5_00a_od5_ok_s0 <|
  b5art5_00a_od5_ok_s1 <|
  b5art5_00a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
