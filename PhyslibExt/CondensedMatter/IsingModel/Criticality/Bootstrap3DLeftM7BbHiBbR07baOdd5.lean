/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baCore

/-!
# Mixed Odd Chunk 5 for `[0.514625,0.515]x[1.378594,1.379297]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7hbbr_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_07ba_od5_0 :
    m7hbbr_07ba_odBoxOk 5
      ⟨96, 97, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_1 :
    m7hbbr_07ba_odBoxOk 5
      ⟨97, 98, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_2 :
    m7hbbr_07ba_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_3 :
    m7hbbr_07ba_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_4 :
    m7hbbr_07ba_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_5 :
    m7hbbr_07ba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_6 :
    m7hbbr_07ba_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_7 :
    m7hbbr_07ba_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_8 :
    m7hbbr_07ba_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_9 :
    m7hbbr_07ba_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_10 :
    m7hbbr_07ba_odBoxOk 5
      ⟨204, 205, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_11 :
    m7hbbr_07ba_odBoxOk 5
      ⟨205, 206, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_12 :
    m7hbbr_07ba_odBoxOk 5
      ⟨206, 207, 32, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_13 :
    m7hbbr_07ba_odBoxOk 5
      ⟨414, 415, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_14 :
    m7hbbr_07ba_odBoxOk 5
      ⟨415, 416, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_15 :
    m7hbbr_07ba_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_16 :
    m7hbbr_07ba_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_17 :
    m7hbbr_07ba_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_18 :
    m7hbbr_07ba_odBoxOk 5
      ⟨419, 420, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_19 :
    m7hbbr_07ba_odBoxOk 5
      ⟨420, 421, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_20 :
    m7hbbr_07ba_odBoxOk 5
      ⟨421, 422, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_21 :
    m7hbbr_07ba_odBoxOk 5
      ⟨422, 423, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_22 :
    m7hbbr_07ba_odBoxOk 5
      ⟨846, 847, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_23 :
    m7hbbr_07ba_odBoxOk 5
      ⟨847, 848, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_24 :
    m7hbbr_07ba_odBoxOk 5
      ⟨848, 849, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_25 :
    m7hbbr_07ba_odBoxOk 5
      ⟨849, 850, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_26 :
    m7hbbr_07ba_odBoxOk 5
      ⟨850, 851, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_27 :
    m7hbbr_07ba_odBoxOk 5
      ⟨851, 852, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_28 :
    m7hbbr_07ba_odBoxOk 5
      ⟨852, 853, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_29 :
    m7hbbr_07ba_odBoxOk 5
      ⟨853, 854, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_30 :
    m7hbbr_07ba_odBoxOk 5
      ⟨854, 855, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_31 :
    m7hbbr_07ba_odBoxOk 5
      ⟨855, 856, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_32 :
    m7hbbr_07ba_odBoxOk 5
      ⟨856, 857, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_33 :
    m7hbbr_07ba_odBoxOk 5
      ⟨857, 858, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_34 :
    m7hbbr_07ba_odBoxOk 5
      ⟨858, 859, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_35 :
    m7hbbr_07ba_odBoxOk 5
      ⟨859, 860, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_36 :
    m7hbbr_07ba_odBoxOk 5
      ⟨860, 861, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_37 :
    m7hbbr_07ba_odBoxOk 5
      ⟨861, 862, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_38 :
    m7hbbr_07ba_odBoxOk 5
      ⟨862, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_39 :
    m7hbbr_07ba_odBoxOk 5
      ⟨863, 864, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_40 :
    m7hbbr_07ba_odBoxOk 5
      ⟨864, 865, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_41 :
    m7hbbr_07ba_odBoxOk 5
      ⟨865, 867, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_42 :
    m7hbbr_07ba_odBoxOk 5
      ⟨867, 869, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_43 :
    m7hbbr_07ba_odBoxOk 5
      ⟨869, 871, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_44 :
    m7hbbr_07ba_odBoxOk 5
      ⟨871, 873, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_45 :
    m7hbbr_07ba_odBoxOk 5
      ⟨873, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_46 :
    m7hbbr_07ba_odBoxOk 5
      ⟨875, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_47 :
    m7hbbr_07ba_odBoxOk 5
      ⟨877, 879, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_48 :
    m7hbbr_07ba_odBoxOk 5
      ⟨879, 881, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_49 :
    m7hbbr_07ba_odBoxOk 5
      ⟨881, 883, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_50 :
    m7hbbr_07ba_odBoxOk 5
      ⟨883, 885, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_51 :
    m7hbbr_07ba_odBoxOk 5
      ⟨885, 887, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_52 :
    m7hbbr_07ba_odBoxOk 5
      ⟨887, 889, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_53 :
    m7hbbr_07ba_odBoxOk 5
      ⟨889, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_54 :
    m7hbbr_07ba_odBoxOk 5
      ⟨893, 897, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_55 :
    m7hbbr_07ba_odBoxOk 5
      ⟨897, 901, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_56 :
    m7hbbr_07ba_odBoxOk 5
      ⟨901, 905, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_57 :
    m7hbbr_07ba_odBoxOk 5
      ⟨905, 909, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_58 :
    m7hbbr_07ba_odBoxOk 5
      ⟨909, 913, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_59 :
    m7hbbr_07ba_odBoxOk 5
      ⟨913, 917, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_60 :
    m7hbbr_07ba_odBoxOk 5
      ⟨917, 921, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_61 :
    m7hbbr_07ba_odBoxOk 5
      ⟨921, 925, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_62 :
    m7hbbr_07ba_odBoxOk 5
      ⟨925, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_63 :
    m7hbbr_07ba_odBoxOk 5
      ⟨929, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_64 :
    m7hbbr_07ba_odBoxOk 5
      ⟨933, 937, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_65 :
    m7hbbr_07ba_odBoxOk 5
      ⟨937, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_66 :
    m7hbbr_07ba_odBoxOk 5
      ⟨941, 949, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_67 :
    m7hbbr_07ba_odBoxOk 5
      ⟨949, 957, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_68 :
    m7hbbr_07ba_odBoxOk 5
      ⟨957, 965, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_69 :
    m7hbbr_07ba_odBoxOk 5
      ⟨965, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_70 :
    m7hbbr_07ba_odBoxOk 5
      ⟨973, 981, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_71 :
    m7hbbr_07ba_odBoxOk 5
      ⟨981, 989, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_72 :
    m7hbbr_07ba_odBoxOk 5
      ⟨989, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_73 :
    m7hbbr_07ba_odBoxOk 5
      ⟨997, 1005, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_74 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1005, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_75 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1013, 1021, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_76 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1021, 1029, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_77 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1029, 1037, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_78 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1037, 1045, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_79 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1045, 1061, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_80 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1061, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_81 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1077, 1093, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_82 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1093, 1109, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_83 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1109, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_84 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1125, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_85 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1141, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_86 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1157, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_87 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1173, 1189, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_88 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1189, 1205, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_89 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1205, 1221, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_90 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1221, 1253, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_91 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1253, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_92 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1285, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_93 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1317, 1349, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_94 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1349, 1381, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_95 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1381, 1413, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_96 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1413, 1445, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_97 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1445, 1477, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_98 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1477, 1509, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_99 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1509, 1541, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_100 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1541, 1573, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_101 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1573, 1637, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_102 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1637, 1701, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_103 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1701, 1765, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_104 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1765, 1829, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_105 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1829, 1893, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_106 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1893, 1957, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_107 :
    m7hbbr_07ba_odBoxOk 5
      ⟨1957, 2021, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_108 :
    m7hbbr_07ba_odBoxOk 5
      ⟨2021, 2085, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_109 :
    m7hbbr_07ba_odBoxOk 5
      ⟨2085, 2149, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_110 :
    m7hbbr_07ba_odBoxOk 5
      ⟨2149, 2213, 128, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_111 :
    m7hbbr_07ba_odBoxOk 5
      ⟨2213, 2277, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_112 :
    m7hbbr_07ba_odBoxOk 5
      ⟨2277, 2405, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_113 :
    m7hbbr_07ba_odBoxOk 5
      ⟨2405, 2533, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_114 :
    m7hbbr_07ba_odBoxOk 5
      ⟨2533, 2661, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_115 :
    m7hbbr_07ba_odBoxOk 5
      ⟨2661, 2789, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_116 :
    m7hbbr_07ba_odBoxOk 5
      ⟨2789, 2917, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_117 :
    m7hbbr_07ba_odBoxOk 5
      ⟨2917, 3045, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_118 :
    m7hbbr_07ba_odBoxOk 5
      ⟨3045, 3173, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_119 :
    m7hbbr_07ba_odBoxOk 5
      ⟨3173, 3301, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_120 :
    m7hbbr_07ba_odBoxOk 5
      ⟨3301, 3429, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_121 :
    m7hbbr_07ba_odBoxOk 5
      ⟨3429, 3557, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_122 :
    m7hbbr_07ba_odBoxOk 5
      ⟨3557, 3813, 128, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_123 :
    m7hbbr_07ba_odBoxOk 5
      ⟨3813, 4069, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_124 :
    m7hbbr_07ba_odBoxOk 5
      ⟨4069, 4325, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_125 :
    m7hbbr_07ba_odBoxOk 5
      ⟨4325, 4581, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_126 :
    m7hbbr_07ba_odBoxOk 5
      ⟨4581, 4837, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_127 :
    m7hbbr_07ba_odBoxOk 5
      ⟨4837, 5093, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_128 :
    m7hbbr_07ba_odBoxOk 5
      ⟨5093, 5349, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_129 :
    m7hbbr_07ba_odBoxOk 5
      ⟨5349, 5605, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_130 :
    m7hbbr_07ba_odBoxOk 5
      ⟨5605, 5861, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_131 :
    m7hbbr_07ba_odBoxOk 5
      ⟨5861, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 5
      48 1
      917 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 5
      48 1
      6 1 (m7hbbr_07ba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_59 <|
  hr
private theorem m7hbbr_07ba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 5
      48 1
      3301 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 5
      48 1
      917 128 (m7hbbr_07ba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_119 <|
  hr
private theorem m7hbbr_07ba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 5
      48 1
      3301 128 m7hbbr_07ba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od5_131 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_07ba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 5
      48 1
      6 1 m7hbbr_07ba_od5_boxes = true :=
  m7hbbr_07ba_od5_ok_s0 <|
  m7hbbr_07ba_od5_ok_s1 <|
  m7hbbr_07ba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
