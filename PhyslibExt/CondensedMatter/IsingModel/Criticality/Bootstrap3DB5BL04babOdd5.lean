/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04babCore

/-!
# Mixed Odd Chunk 5 for `[0.518225,0.5184]x[1.3835,1.383969]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b5bl_04bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04bab_od5_0 :
    b5bl_04bab_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_1 :
    b5bl_04bab_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_2 :
    b5bl_04bab_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_3 :
    b5bl_04bab_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_4 :
    b5bl_04bab_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_5 :
    b5bl_04bab_odBoxOk 5
      ⟨199, 200, 32, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_6 :
    b5bl_04bab_odBoxOk 5
      ⟨400, 401, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_7 :
    b5bl_04bab_odBoxOk 5
      ⟨401, 402, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_8 :
    b5bl_04bab_odBoxOk 5
      ⟨402, 403, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_9 :
    b5bl_04bab_odBoxOk 5
      ⟨806, 807, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_10 :
    b5bl_04bab_odBoxOk 5
      ⟨807, 808, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_11 :
    b5bl_04bab_odBoxOk 5
      ⟨808, 809, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_12 :
    b5bl_04bab_odBoxOk 5
      ⟨809, 810, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_13 :
    b5bl_04bab_odBoxOk 5
      ⟨810, 811, 128, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_14 :
    b5bl_04bab_odBoxOk 5
      ⟨811, 812, 128, 42, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_15 :
    b5bl_04bab_odBoxOk 5
      ⟨812, 813, 128, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_16 :
    b5bl_04bab_odBoxOk 5
      ⟨813, 814, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_17 :
    b5bl_04bab_odBoxOk 5
      ⟨814, 815, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_18 :
    b5bl_04bab_odBoxOk 5
      ⟨815, 816, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_19 :
    b5bl_04bab_odBoxOk 5
      ⟨816, 817, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_20 :
    b5bl_04bab_odBoxOk 5
      ⟨817, 819, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_21 :
    b5bl_04bab_odBoxOk 5
      ⟨819, 821, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_22 :
    b5bl_04bab_odBoxOk 5
      ⟨821, 823, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_23 :
    b5bl_04bab_odBoxOk 5
      ⟨823, 825, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_24 :
    b5bl_04bab_odBoxOk 5
      ⟨825, 827, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_25 :
    b5bl_04bab_odBoxOk 5
      ⟨827, 829, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_26 :
    b5bl_04bab_odBoxOk 5
      ⟨829, 831, 128, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_27 :
    b5bl_04bab_odBoxOk 5
      ⟨831, 833, 128, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_28 :
    b5bl_04bab_odBoxOk 5
      ⟨833, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_29 :
    b5bl_04bab_odBoxOk 5
      ⟨835, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_30 :
    b5bl_04bab_odBoxOk 5
      ⟨837, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_31 :
    b5bl_04bab_odBoxOk 5
      ⟨839, 841, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_32 :
    b5bl_04bab_odBoxOk 5
      ⟨841, 843, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_33 :
    b5bl_04bab_odBoxOk 5
      ⟨843, 845, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_34 :
    b5bl_04bab_odBoxOk 5
      ⟨845, 847, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_35 :
    b5bl_04bab_odBoxOk 5
      ⟨847, 851, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_36 :
    b5bl_04bab_odBoxOk 5
      ⟨851, 855, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_37 :
    b5bl_04bab_odBoxOk 5
      ⟨855, 859, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_38 :
    b5bl_04bab_odBoxOk 5
      ⟨859, 863, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_39 :
    b5bl_04bab_odBoxOk 5
      ⟨863, 867, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_40 :
    b5bl_04bab_odBoxOk 5
      ⟨867, 869, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_41 :
    b5bl_04bab_odBoxOk 5
      ⟨869, 871, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_42 :
    b5bl_04bab_odBoxOk 5
      ⟨871, 873, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_43 :
    b5bl_04bab_odBoxOk 5
      ⟨873, 875, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_44 :
    b5bl_04bab_odBoxOk 5
      ⟨875, 877, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_45 :
    b5bl_04bab_odBoxOk 5
      ⟨877, 879, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_46 :
    b5bl_04bab_odBoxOk 5
      ⟨879, 881, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_47 :
    b5bl_04bab_odBoxOk 5
      ⟨881, 883, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_48 :
    b5bl_04bab_odBoxOk 5
      ⟨883, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_49 :
    b5bl_04bab_odBoxOk 5
      ⟨885, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_50 :
    b5bl_04bab_odBoxOk 5
      ⟨887, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_51 :
    b5bl_04bab_odBoxOk 5
      ⟨889, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_52 :
    b5bl_04bab_odBoxOk 5
      ⟨891, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_53 :
    b5bl_04bab_odBoxOk 5
      ⟨893, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_54 :
    b5bl_04bab_odBoxOk 5
      ⟨895, 897, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_55 :
    b5bl_04bab_odBoxOk 5
      ⟨897, 899, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_56 :
    b5bl_04bab_odBoxOk 5
      ⟨899, 901, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_57 :
    b5bl_04bab_odBoxOk 5
      ⟨901, 903, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_58 :
    b5bl_04bab_odBoxOk 5
      ⟨903, 905, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_59 :
    b5bl_04bab_odBoxOk 5
      ⟨905, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_60 :
    b5bl_04bab_odBoxOk 5
      ⟨907, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_61 :
    b5bl_04bab_odBoxOk 5
      ⟨909, 911, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_62 :
    b5bl_04bab_odBoxOk 5
      ⟨911, 913, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_63 :
    b5bl_04bab_odBoxOk 5
      ⟨913, 915, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_64 :
    b5bl_04bab_odBoxOk 5
      ⟨915, 917, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_65 :
    b5bl_04bab_odBoxOk 5
      ⟨917, 921, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_66 :
    b5bl_04bab_odBoxOk 5
      ⟨921, 925, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_67 :
    b5bl_04bab_odBoxOk 5
      ⟨925, 929, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_68 :
    b5bl_04bab_odBoxOk 5
      ⟨929, 933, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_69 :
    b5bl_04bab_odBoxOk 5
      ⟨933, 937, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_70 :
    b5bl_04bab_odBoxOk 5
      ⟨937, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_71 :
    b5bl_04bab_odBoxOk 5
      ⟨941, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_72 :
    b5bl_04bab_odBoxOk 5
      ⟨945, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_73 :
    b5bl_04bab_odBoxOk 5
      ⟨949, 957, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_74 :
    b5bl_04bab_odBoxOk 5
      ⟨957, 965, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_75 :
    b5bl_04bab_odBoxOk 5
      ⟨965, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_76 :
    b5bl_04bab_odBoxOk 5
      ⟨973, 981, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_77 :
    b5bl_04bab_odBoxOk 5
      ⟨981, 989, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_78 :
    b5bl_04bab_odBoxOk 5
      ⟨989, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_79 :
    b5bl_04bab_odBoxOk 5
      ⟨997, 1005, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_80 :
    b5bl_04bab_odBoxOk 5
      ⟨1005, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_81 :
    b5bl_04bab_odBoxOk 5
      ⟨1013, 1021, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_82 :
    b5bl_04bab_odBoxOk 5
      ⟨1021, 1037, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_83 :
    b5bl_04bab_odBoxOk 5
      ⟨1037, 1053, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_84 :
    b5bl_04bab_odBoxOk 5
      ⟨1053, 1069, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_85 :
    b5bl_04bab_odBoxOk 5
      ⟨1069, 1085, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_86 :
    b5bl_04bab_odBoxOk 5
      ⟨1085, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_87 :
    b5bl_04bab_odBoxOk 5
      ⟨1101, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_88 :
    b5bl_04bab_odBoxOk 5
      ⟨1117, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_89 :
    b5bl_04bab_odBoxOk 5
      ⟨1133, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_90 :
    b5bl_04bab_odBoxOk 5
      ⟨1149, 1165, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_91 :
    b5bl_04bab_odBoxOk 5
      ⟨1165, 1181, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_92 :
    b5bl_04bab_odBoxOk 5
      ⟨1181, 1197, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_93 :
    b5bl_04bab_odBoxOk 5
      ⟨1197, 1229, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_94 :
    b5bl_04bab_odBoxOk 5
      ⟨1229, 1261, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_95 :
    b5bl_04bab_odBoxOk 5
      ⟨1261, 1293, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_96 :
    b5bl_04bab_odBoxOk 5
      ⟨1293, 1325, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_97 :
    b5bl_04bab_odBoxOk 5
      ⟨1325, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_98 :
    b5bl_04bab_odBoxOk 5
      ⟨1357, 1389, 128, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_99 :
    b5bl_04bab_odBoxOk 5
      ⟨1389, 1421, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_100 :
    b5bl_04bab_odBoxOk 5
      ⟨1421, 1453, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_101 :
    b5bl_04bab_odBoxOk 5
      ⟨1453, 1485, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_102 :
    b5bl_04bab_odBoxOk 5
      ⟨1485, 1517, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_103 :
    b5bl_04bab_odBoxOk 5
      ⟨1517, 1549, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_104 :
    b5bl_04bab_odBoxOk 5
      ⟨1549, 1581, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_105 :
    b5bl_04bab_odBoxOk 5
      ⟨1581, 1613, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_106 :
    b5bl_04bab_odBoxOk 5
      ⟨1613, 1645, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_107 :
    b5bl_04bab_odBoxOk 5
      ⟨1645, 1677, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_108 :
    b5bl_04bab_odBoxOk 5
      ⟨1677, 1709, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_109 :
    b5bl_04bab_odBoxOk 5
      ⟨1709, 1741, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_110 :
    b5bl_04bab_odBoxOk 5
      ⟨1741, 1805, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_111 :
    b5bl_04bab_odBoxOk 5
      ⟨1805, 1869, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_112 :
    b5bl_04bab_odBoxOk 5
      ⟨1869, 1933, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_113 :
    b5bl_04bab_odBoxOk 5
      ⟨1933, 1997, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_114 :
    b5bl_04bab_odBoxOk 5
      ⟨1997, 2061, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_115 :
    b5bl_04bab_odBoxOk 5
      ⟨2061, 2125, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_116 :
    b5bl_04bab_odBoxOk 5
      ⟨2125, 2189, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_117 :
    b5bl_04bab_odBoxOk 5
      ⟨2189, 2253, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_118 :
    b5bl_04bab_odBoxOk 5
      ⟨2253, 2317, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_119 :
    b5bl_04bab_odBoxOk 5
      ⟨2317, 2381, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_120 :
    b5bl_04bab_odBoxOk 5
      ⟨2381, 2445, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_121 :
    b5bl_04bab_odBoxOk 5
      ⟨2445, 2509, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_122 :
    b5bl_04bab_odBoxOk 5
      ⟨2509, 2573, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_123 :
    b5bl_04bab_odBoxOk 5
      ⟨2573, 2637, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_124 :
    b5bl_04bab_odBoxOk 5
      ⟨2637, 2765, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_125 :
    b5bl_04bab_odBoxOk 5
      ⟨2765, 2893, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_126 :
    b5bl_04bab_odBoxOk 5
      ⟨2893, 3021, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_127 :
    b5bl_04bab_odBoxOk 5
      ⟨3021, 3149, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_128 :
    b5bl_04bab_odBoxOk 5
      ⟨3149, 3277, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_129 :
    b5bl_04bab_odBoxOk 5
      ⟨3277, 3405, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_130 :
    b5bl_04bab_odBoxOk 5
      ⟨3405, 3533, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_131 :
    b5bl_04bab_odBoxOk 5
      ⟨3533, 3661, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_132 :
    b5bl_04bab_odBoxOk 5
      ⟨3661, 3789, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_133 :
    b5bl_04bab_odBoxOk 5
      ⟨3789, 3917, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_134 :
    b5bl_04bab_odBoxOk 5
      ⟨3917, 4173, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_135 :
    b5bl_04bab_odBoxOk 5
      ⟨4173, 4429, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_136 :
    b5bl_04bab_odBoxOk 5
      ⟨4429, 4685, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_137 :
    b5bl_04bab_odBoxOk 5
      ⟨4685, 4941, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_138 :
    b5bl_04bab_odBoxOk 5
      ⟨4941, 5197, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_139 :
    b5bl_04bab_odBoxOk 5
      ⟨5197, 5453, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_140 :
    b5bl_04bab_odBoxOk 5
      ⟨5453, 5709, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_141 :
    b5bl_04bab_odBoxOk 5
      ⟨5709, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 5
      48 1
      907 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 5
      48 1
      6 1 (b5bl_04bab_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_59 <|
  hr
private theorem b5bl_04bab_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 5
      48 1
      2381 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 5
      48 1
      907 128 (b5bl_04bab_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_119 <|
  hr
private theorem b5bl_04bab_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 5
      48 1
      2381 128 b5bl_04bab_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od5_141 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_04bab_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 5
      48 1
      6 1 b5bl_04bab_od5_boxes = true :=
  b5bl_04bab_od5_ok_s0 <|
  b5bl_04bab_od5_ok_s1 <|
  b5bl_04bab_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
