/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T700baCore

/-!
# Mixed Odd Chunk 5 for `[0.514625,0.515]x[1.37325,1.373875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7hr2t7_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t7_00ba_od5_0 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_1 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_2 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_3 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_4 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_5 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_6 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨200, 201, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_7 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨201, 202, 32, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_8 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_9 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_10 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_11 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_12 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_13 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_14 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_15 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨411, 413, 64, 42, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_16 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨413, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_17 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨415, 417, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_18 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_19 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_20 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_21 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_22 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_23 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_24 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_25 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_26 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_27 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_28 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_29 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_30 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_31 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_32 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_33 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_34 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_35 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_36 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_37 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_38 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_39 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨438, 439, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_40 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨439, 440, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_41 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨880, 881, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_42 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨881, 882, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_43 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨882, 883, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_44 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨883, 884, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_45 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨884, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_46 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨885, 886, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_47 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨886, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_48 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨887, 888, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_49 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨888, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_50 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨889, 891, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_51 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨891, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_52 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨893, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_53 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨895, 897, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_54 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨897, 899, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_55 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨899, 901, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_56 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨901, 905, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_57 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨905, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_58 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨909, 913, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_59 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨913, 917, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_60 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨917, 921, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_61 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨921, 925, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_62 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨925, 933, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_63 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨933, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_64 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨941, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_65 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨949, 957, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_66 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨957, 965, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_67 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨965, 973, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_68 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨973, 989, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_69 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨989, 1005, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_70 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1005, 1021, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_71 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1021, 1037, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_72 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1037, 1053, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_73 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1053, 1069, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_74 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1069, 1085, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_75 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1085, 1117, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_76 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1117, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_77 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1149, 1181, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_78 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1181, 1213, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_79 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1213, 1245, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_80 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1245, 1277, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_81 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1277, 1309, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_82 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1309, 1341, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_83 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1341, 1405, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_84 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1405, 1469, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_85 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1469, 1533, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_86 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1533, 1597, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_87 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1597, 1661, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_88 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1661, 1725, 128, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_89 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1725, 1789, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_90 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1789, 1853, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_91 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1853, 1917, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_92 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨1917, 2045, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_93 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨2045, 2173, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_94 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨2173, 2301, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_95 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨2301, 2429, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_96 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨2429, 2557, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_97 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨2557, 2685, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_98 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨2685, 2813, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_99 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨2813, 2941, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_100 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨2941, 3069, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_101 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3069, 3197, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_102 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3197, 3325, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_103 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3325, 3581, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_104 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3581, 3837, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_105 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨3837, 4093, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_106 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨4093, 4349, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_107 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨4349, 4605, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_108 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨4605, 4861, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_109 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨4861, 5117, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_110 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨5117, 5373, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_111 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨5373, 5629, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_112 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨5629, 5885, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_113 :
    m7hr2t7_00ba_odBoxOk 5
      ⟨5885, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 5
      48 1
      917 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 5
      48 1
      6 1 (m7hr2t7_00ba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_59 <|
  hr
private theorem m7hr2t7_00ba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 5
      48 1
      917 128 m7hr2t7_00ba_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od5_113 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr2t7_00ba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 5
      48 1
      6 1 m7hr2t7_00ba_od5_boxes = true :=
  m7hr2t7_00ba_od5_ok_s0 <|
  m7hr2t7_00ba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
