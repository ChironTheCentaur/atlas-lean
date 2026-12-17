/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA06bbaCore

/-!
# Mixed Odd Chunk 5 for `[0.5165,0.51675]x[1.376406,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9aba_06bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_06bba_od5_0 :
    m9aba_06bba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_1 :
    m9aba_06bba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_2 :
    m9aba_06bba_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_3 :
    m9aba_06bba_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_4 :
    m9aba_06bba_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_5 :
    m9aba_06bba_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_6 :
    m9aba_06bba_odBoxOk 5
      ⟨200, 201, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_7 :
    m9aba_06bba_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_8 :
    m9aba_06bba_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_9 :
    m9aba_06bba_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_10 :
    m9aba_06bba_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_11 :
    m9aba_06bba_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_12 :
    m9aba_06bba_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_13 :
    m9aba_06bba_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_14 :
    m9aba_06bba_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_15 :
    m9aba_06bba_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_16 :
    m9aba_06bba_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_17 :
    m9aba_06bba_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_18 :
    m9aba_06bba_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_19 :
    m9aba_06bba_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_20 :
    m9aba_06bba_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_21 :
    m9aba_06bba_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_22 :
    m9aba_06bba_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_23 :
    m9aba_06bba_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_24 :
    m9aba_06bba_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_25 :
    m9aba_06bba_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_26 :
    m9aba_06bba_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_27 :
    m9aba_06bba_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_28 :
    m9aba_06bba_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_29 :
    m9aba_06bba_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_30 :
    m9aba_06bba_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_31 :
    m9aba_06bba_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_32 :
    m9aba_06bba_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_33 :
    m9aba_06bba_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_34 :
    m9aba_06bba_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_35 :
    m9aba_06bba_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_36 :
    m9aba_06bba_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_37 :
    m9aba_06bba_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_38 :
    m9aba_06bba_odBoxOk 5
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_39 :
    m9aba_06bba_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_40 :
    m9aba_06bba_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_41 :
    m9aba_06bba_odBoxOk 5
      ⟨436, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_42 :
    m9aba_06bba_odBoxOk 5
      ⟨437, 438, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_43 :
    m9aba_06bba_odBoxOk 5
      ⟨438, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_44 :
    m9aba_06bba_odBoxOk 5
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_45 :
    m9aba_06bba_odBoxOk 5
      ⟨440, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_46 :
    m9aba_06bba_odBoxOk 5
      ⟨441, 442, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_47 :
    m9aba_06bba_odBoxOk 5
      ⟨442, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_48 :
    m9aba_06bba_odBoxOk 5
      ⟨443, 444, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_49 :
    m9aba_06bba_odBoxOk 5
      ⟨444, 445, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_50 :
    m9aba_06bba_odBoxOk 5
      ⟨445, 446, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_51 :
    m9aba_06bba_odBoxOk 5
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_52 :
    m9aba_06bba_odBoxOk 5
      ⟨893, 894, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_53 :
    m9aba_06bba_odBoxOk 5
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_54 :
    m9aba_06bba_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_55 :
    m9aba_06bba_odBoxOk 5
      ⟨896, 897, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_56 :
    m9aba_06bba_odBoxOk 5
      ⟨897, 898, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_57 :
    m9aba_06bba_odBoxOk 5
      ⟨898, 899, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_58 :
    m9aba_06bba_odBoxOk 5
      ⟨899, 900, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_59 :
    m9aba_06bba_odBoxOk 5
      ⟨900, 901, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_60 :
    m9aba_06bba_odBoxOk 5
      ⟨901, 902, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_61 :
    m9aba_06bba_odBoxOk 5
      ⟨902, 903, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_62 :
    m9aba_06bba_odBoxOk 5
      ⟨903, 905, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_63 :
    m9aba_06bba_odBoxOk 5
      ⟨905, 907, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_64 :
    m9aba_06bba_odBoxOk 5
      ⟨907, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_65 :
    m9aba_06bba_odBoxOk 5
      ⟨909, 911, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_66 :
    m9aba_06bba_odBoxOk 5
      ⟨911, 913, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_67 :
    m9aba_06bba_odBoxOk 5
      ⟨913, 915, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_68 :
    m9aba_06bba_odBoxOk 5
      ⟨915, 917, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_69 :
    m9aba_06bba_odBoxOk 5
      ⟨917, 919, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_70 :
    m9aba_06bba_odBoxOk 5
      ⟨919, 921, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_71 :
    m9aba_06bba_odBoxOk 5
      ⟨921, 925, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_72 :
    m9aba_06bba_odBoxOk 5
      ⟨925, 929, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_73 :
    m9aba_06bba_odBoxOk 5
      ⟨929, 933, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_74 :
    m9aba_06bba_odBoxOk 5
      ⟨933, 937, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_75 :
    m9aba_06bba_odBoxOk 5
      ⟨937, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_76 :
    m9aba_06bba_odBoxOk 5
      ⟨941, 945, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_77 :
    m9aba_06bba_odBoxOk 5
      ⟨945, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_78 :
    m9aba_06bba_odBoxOk 5
      ⟨949, 953, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_79 :
    m9aba_06bba_odBoxOk 5
      ⟨953, 961, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_80 :
    m9aba_06bba_odBoxOk 5
      ⟨961, 969, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_81 :
    m9aba_06bba_odBoxOk 5
      ⟨969, 977, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_82 :
    m9aba_06bba_odBoxOk 5
      ⟨977, 985, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_83 :
    m9aba_06bba_odBoxOk 5
      ⟨985, 993, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_84 :
    m9aba_06bba_odBoxOk 5
      ⟨993, 1001, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_85 :
    m9aba_06bba_odBoxOk 5
      ⟨1001, 1009, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_86 :
    m9aba_06bba_odBoxOk 5
      ⟨1009, 1017, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_87 :
    m9aba_06bba_odBoxOk 5
      ⟨1017, 1025, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_88 :
    m9aba_06bba_odBoxOk 5
      ⟨1025, 1033, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_89 :
    m9aba_06bba_odBoxOk 5
      ⟨1033, 1049, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_90 :
    m9aba_06bba_odBoxOk 5
      ⟨1049, 1065, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_91 :
    m9aba_06bba_odBoxOk 5
      ⟨1065, 1081, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_92 :
    m9aba_06bba_odBoxOk 5
      ⟨1081, 1097, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_93 :
    m9aba_06bba_odBoxOk 5
      ⟨1097, 1113, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_94 :
    m9aba_06bba_odBoxOk 5
      ⟨1113, 1129, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_95 :
    m9aba_06bba_odBoxOk 5
      ⟨1129, 1145, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_96 :
    m9aba_06bba_odBoxOk 5
      ⟨1145, 1161, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_97 :
    m9aba_06bba_odBoxOk 5
      ⟨1161, 1177, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_98 :
    m9aba_06bba_odBoxOk 5
      ⟨1177, 1193, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_99 :
    m9aba_06bba_odBoxOk 5
      ⟨1193, 1209, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_100 :
    m9aba_06bba_odBoxOk 5
      ⟨1209, 1225, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_101 :
    m9aba_06bba_odBoxOk 5
      ⟨1225, 1257, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_102 :
    m9aba_06bba_odBoxOk 5
      ⟨1257, 1289, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_103 :
    m9aba_06bba_odBoxOk 5
      ⟨1289, 1321, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_104 :
    m9aba_06bba_odBoxOk 5
      ⟨1321, 1353, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_105 :
    m9aba_06bba_odBoxOk 5
      ⟨1353, 1385, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_106 :
    m9aba_06bba_odBoxOk 5
      ⟨1385, 1417, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_107 :
    m9aba_06bba_odBoxOk 5
      ⟨1417, 1449, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_108 :
    m9aba_06bba_odBoxOk 5
      ⟨1449, 1481, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_109 :
    m9aba_06bba_odBoxOk 5
      ⟨1481, 1513, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_110 :
    m9aba_06bba_odBoxOk 5
      ⟨1513, 1545, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_111 :
    m9aba_06bba_odBoxOk 5
      ⟨1545, 1577, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_112 :
    m9aba_06bba_odBoxOk 5
      ⟨1577, 1609, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_113 :
    m9aba_06bba_odBoxOk 5
      ⟨1609, 1641, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_114 :
    m9aba_06bba_odBoxOk 5
      ⟨1641, 1673, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_115 :
    m9aba_06bba_odBoxOk 5
      ⟨1673, 1705, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_116 :
    m9aba_06bba_odBoxOk 5
      ⟨1705, 1737, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_117 :
    m9aba_06bba_odBoxOk 5
      ⟨1737, 1769, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_118 :
    m9aba_06bba_odBoxOk 5
      ⟨1769, 1801, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_119 :
    m9aba_06bba_odBoxOk 5
      ⟨1801, 1833, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_120 :
    m9aba_06bba_odBoxOk 5
      ⟨1833, 1865, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_121 :
    m9aba_06bba_odBoxOk 5
      ⟨1865, 1897, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_122 :
    m9aba_06bba_odBoxOk 5
      ⟨1897, 1961, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_123 :
    m9aba_06bba_odBoxOk 5
      ⟨1961, 2025, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_124 :
    m9aba_06bba_odBoxOk 5
      ⟨2025, 2089, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_125 :
    m9aba_06bba_odBoxOk 5
      ⟨2089, 2153, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_126 :
    m9aba_06bba_odBoxOk 5
      ⟨2153, 2217, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_127 :
    m9aba_06bba_odBoxOk 5
      ⟨2217, 2281, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_128 :
    m9aba_06bba_odBoxOk 5
      ⟨2281, 2345, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_129 :
    m9aba_06bba_odBoxOk 5
      ⟨2345, 2409, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_130 :
    m9aba_06bba_odBoxOk 5
      ⟨2409, 2473, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_131 :
    m9aba_06bba_odBoxOk 5
      ⟨2473, 2537, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_132 :
    m9aba_06bba_odBoxOk 5
      ⟨2537, 2601, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_133 :
    m9aba_06bba_odBoxOk 5
      ⟨2601, 2665, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_134 :
    m9aba_06bba_odBoxOk 5
      ⟨2665, 2729, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_135 :
    m9aba_06bba_odBoxOk 5
      ⟨2729, 2793, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_136 :
    m9aba_06bba_odBoxOk 5
      ⟨2793, 2857, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_137 :
    m9aba_06bba_odBoxOk 5
      ⟨2857, 2985, 128, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_138 :
    m9aba_06bba_odBoxOk 5
      ⟨2985, 3113, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_139 :
    m9aba_06bba_odBoxOk 5
      ⟨3113, 3241, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_140 :
    m9aba_06bba_odBoxOk 5
      ⟨3241, 3369, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_141 :
    m9aba_06bba_odBoxOk 5
      ⟨3369, 3497, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_142 :
    m9aba_06bba_odBoxOk 5
      ⟨3497, 3625, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_143 :
    m9aba_06bba_odBoxOk 5
      ⟨3625, 3753, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_144 :
    m9aba_06bba_odBoxOk 5
      ⟨3753, 3881, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_145 :
    m9aba_06bba_odBoxOk 5
      ⟨3881, 4009, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_146 :
    m9aba_06bba_odBoxOk 5
      ⟨4009, 4137, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_147 :
    m9aba_06bba_odBoxOk 5
      ⟨4137, 4265, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_148 :
    m9aba_06bba_odBoxOk 5
      ⟨4265, 4393, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_149 :
    m9aba_06bba_odBoxOk 5
      ⟨4393, 4649, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_150 :
    m9aba_06bba_odBoxOk 5
      ⟨4649, 4905, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_151 :
    m9aba_06bba_odBoxOk 5
      ⟨4905, 5161, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_152 :
    m9aba_06bba_odBoxOk 5
      ⟨5161, 5417, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_153 :
    m9aba_06bba_odBoxOk 5
      ⟨5417, 5673, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_154 :
    m9aba_06bba_odBoxOk 5
      ⟨11346, 11817, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_155 :
    m9aba_06bba_odBoxOk 5
      ⟨11817, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 5
      48 1
      901 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 5
      48 1
      6 1 (m9aba_06bba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_59 <|
  hr
private theorem m9aba_06bba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 5
      48 1
      1833 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 5
      48 1
      901 128 (m9aba_06bba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_119 <|
  hr
private theorem m9aba_06bba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 5
      48 1
      1833 128 m9aba_06bba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od5_155 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_06bba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 5
      48 1
      6 1 m9aba_06bba_od5_boxes = true :=
  m9aba_06bba_od5_ok_s0 <|
  m9aba_06bba_od5_ok_s1 <|
  m9aba_06bba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
