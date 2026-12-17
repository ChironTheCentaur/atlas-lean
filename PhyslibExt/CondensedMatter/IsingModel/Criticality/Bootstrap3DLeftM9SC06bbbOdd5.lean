/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06bbbCore

/-!
# Mixed Odd Chunk 5 for `[0.51675,0.517]x[1.37725,1.3775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9sc_06bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_06bbb_od5_0 :
    m9sc_06bbb_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_1 :
    m9sc_06bbb_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_2 :
    m9sc_06bbb_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_3 :
    m9sc_06bbb_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_4 :
    m9sc_06bbb_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_5 :
    m9sc_06bbb_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_6 :
    m9sc_06bbb_odBoxOk 5
      ⟨200, 201, 32, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_7 :
    m9sc_06bbb_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_8 :
    m9sc_06bbb_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_9 :
    m9sc_06bbb_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_10 :
    m9sc_06bbb_odBoxOk 5
      ⟨810, 811, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_11 :
    m9sc_06bbb_odBoxOk 5
      ⟨811, 812, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_12 :
    m9sc_06bbb_odBoxOk 5
      ⟨812, 813, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_13 :
    m9sc_06bbb_odBoxOk 5
      ⟨813, 814, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_14 :
    m9sc_06bbb_odBoxOk 5
      ⟨814, 815, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_15 :
    m9sc_06bbb_odBoxOk 5
      ⟨815, 816, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_16 :
    m9sc_06bbb_odBoxOk 5
      ⟨816, 817, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_17 :
    m9sc_06bbb_odBoxOk 5
      ⟨817, 818, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_18 :
    m9sc_06bbb_odBoxOk 5
      ⟨818, 819, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_19 :
    m9sc_06bbb_odBoxOk 5
      ⟨819, 820, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_20 :
    m9sc_06bbb_odBoxOk 5
      ⟨820, 821, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_21 :
    m9sc_06bbb_odBoxOk 5
      ⟨821, 822, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_22 :
    m9sc_06bbb_odBoxOk 5
      ⟨822, 823, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_23 :
    m9sc_06bbb_odBoxOk 5
      ⟨823, 825, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_24 :
    m9sc_06bbb_odBoxOk 5
      ⟨825, 827, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_25 :
    m9sc_06bbb_odBoxOk 5
      ⟨827, 829, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_26 :
    m9sc_06bbb_odBoxOk 5
      ⟨829, 831, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_27 :
    m9sc_06bbb_odBoxOk 5
      ⟨831, 833, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_28 :
    m9sc_06bbb_odBoxOk 5
      ⟨833, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_29 :
    m9sc_06bbb_odBoxOk 5
      ⟨835, 837, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_30 :
    m9sc_06bbb_odBoxOk 5
      ⟨837, 839, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_31 :
    m9sc_06bbb_odBoxOk 5
      ⟨839, 841, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_32 :
    m9sc_06bbb_odBoxOk 5
      ⟨841, 843, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_33 :
    m9sc_06bbb_odBoxOk 5
      ⟨843, 845, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_34 :
    m9sc_06bbb_odBoxOk 5
      ⟨845, 847, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_35 :
    m9sc_06bbb_odBoxOk 5
      ⟨847, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_36 :
    m9sc_06bbb_odBoxOk 5
      ⟨849, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_37 :
    m9sc_06bbb_odBoxOk 5
      ⟨851, 853, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_38 :
    m9sc_06bbb_odBoxOk 5
      ⟨853, 855, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_39 :
    m9sc_06bbb_odBoxOk 5
      ⟨855, 857, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_40 :
    m9sc_06bbb_odBoxOk 5
      ⟨857, 859, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_41 :
    m9sc_06bbb_odBoxOk 5
      ⟨859, 861, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_42 :
    m9sc_06bbb_odBoxOk 5
      ⟨861, 863, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_43 :
    m9sc_06bbb_odBoxOk 5
      ⟨863, 865, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_44 :
    m9sc_06bbb_odBoxOk 5
      ⟨865, 867, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_45 :
    m9sc_06bbb_odBoxOk 5
      ⟨867, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_46 :
    m9sc_06bbb_odBoxOk 5
      ⟨869, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_47 :
    m9sc_06bbb_odBoxOk 5
      ⟨871, 873, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_48 :
    m9sc_06bbb_odBoxOk 5
      ⟨873, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_49 :
    m9sc_06bbb_odBoxOk 5
      ⟨875, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_50 :
    m9sc_06bbb_odBoxOk 5
      ⟨877, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_51 :
    m9sc_06bbb_odBoxOk 5
      ⟨879, 881, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_52 :
    m9sc_06bbb_odBoxOk 5
      ⟨881, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_53 :
    m9sc_06bbb_odBoxOk 5
      ⟨883, 885, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_54 :
    m9sc_06bbb_odBoxOk 5
      ⟨885, 886, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_55 :
    m9sc_06bbb_odBoxOk 5
      ⟨886, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_56 :
    m9sc_06bbb_odBoxOk 5
      ⟨887, 888, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_57 :
    m9sc_06bbb_odBoxOk 5
      ⟨888, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_58 :
    m9sc_06bbb_odBoxOk 5
      ⟨889, 890, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_59 :
    m9sc_06bbb_odBoxOk 5
      ⟨890, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_60 :
    m9sc_06bbb_odBoxOk 5
      ⟨891, 892, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_61 :
    m9sc_06bbb_odBoxOk 5
      ⟨892, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_62 :
    m9sc_06bbb_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_63 :
    m9sc_06bbb_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_64 :
    m9sc_06bbb_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_65 :
    m9sc_06bbb_odBoxOk 5
      ⟨896, 897, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_66 :
    m9sc_06bbb_odBoxOk 5
      ⟨897, 898, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_67 :
    m9sc_06bbb_odBoxOk 5
      ⟨898, 899, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_68 :
    m9sc_06bbb_odBoxOk 5
      ⟨899, 900, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_69 :
    m9sc_06bbb_odBoxOk 5
      ⟨900, 901, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_70 :
    m9sc_06bbb_odBoxOk 5
      ⟨901, 903, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_71 :
    m9sc_06bbb_odBoxOk 5
      ⟨903, 905, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_72 :
    m9sc_06bbb_odBoxOk 5
      ⟨905, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_73 :
    m9sc_06bbb_odBoxOk 5
      ⟨907, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_74 :
    m9sc_06bbb_odBoxOk 5
      ⟨909, 911, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_75 :
    m9sc_06bbb_odBoxOk 5
      ⟨911, 913, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_76 :
    m9sc_06bbb_odBoxOk 5
      ⟨913, 915, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_77 :
    m9sc_06bbb_odBoxOk 5
      ⟨915, 917, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_78 :
    m9sc_06bbb_odBoxOk 5
      ⟨917, 921, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_79 :
    m9sc_06bbb_odBoxOk 5
      ⟨921, 925, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_80 :
    m9sc_06bbb_odBoxOk 5
      ⟨925, 929, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_81 :
    m9sc_06bbb_odBoxOk 5
      ⟨929, 933, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_82 :
    m9sc_06bbb_odBoxOk 5
      ⟨933, 937, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_83 :
    m9sc_06bbb_odBoxOk 5
      ⟨937, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_84 :
    m9sc_06bbb_odBoxOk 5
      ⟨941, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_85 :
    m9sc_06bbb_odBoxOk 5
      ⟨945, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_86 :
    m9sc_06bbb_odBoxOk 5
      ⟨949, 957, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_87 :
    m9sc_06bbb_odBoxOk 5
      ⟨957, 965, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_88 :
    m9sc_06bbb_odBoxOk 5
      ⟨965, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_89 :
    m9sc_06bbb_odBoxOk 5
      ⟨973, 981, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_90 :
    m9sc_06bbb_odBoxOk 5
      ⟨981, 989, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_91 :
    m9sc_06bbb_odBoxOk 5
      ⟨989, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_92 :
    m9sc_06bbb_odBoxOk 5
      ⟨997, 1005, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_93 :
    m9sc_06bbb_odBoxOk 5
      ⟨1005, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_94 :
    m9sc_06bbb_odBoxOk 5
      ⟨1013, 1021, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_95 :
    m9sc_06bbb_odBoxOk 5
      ⟨1021, 1037, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_96 :
    m9sc_06bbb_odBoxOk 5
      ⟨1037, 1053, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_97 :
    m9sc_06bbb_odBoxOk 5
      ⟨1053, 1069, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_98 :
    m9sc_06bbb_odBoxOk 5
      ⟨1069, 1085, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_99 :
    m9sc_06bbb_odBoxOk 5
      ⟨1085, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_100 :
    m9sc_06bbb_odBoxOk 5
      ⟨1101, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_101 :
    m9sc_06bbb_odBoxOk 5
      ⟨1117, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_102 :
    m9sc_06bbb_odBoxOk 5
      ⟨1133, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_103 :
    m9sc_06bbb_odBoxOk 5
      ⟨1149, 1165, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_104 :
    m9sc_06bbb_odBoxOk 5
      ⟨1165, 1181, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_105 :
    m9sc_06bbb_odBoxOk 5
      ⟨1181, 1197, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_106 :
    m9sc_06bbb_odBoxOk 5
      ⟨1197, 1213, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_107 :
    m9sc_06bbb_odBoxOk 5
      ⟨1213, 1245, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_108 :
    m9sc_06bbb_odBoxOk 5
      ⟨1245, 1277, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_109 :
    m9sc_06bbb_odBoxOk 5
      ⟨1277, 1309, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_110 :
    m9sc_06bbb_odBoxOk 5
      ⟨1309, 1341, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_111 :
    m9sc_06bbb_odBoxOk 5
      ⟨1341, 1373, 128, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_112 :
    m9sc_06bbb_odBoxOk 5
      ⟨1373, 1405, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_113 :
    m9sc_06bbb_odBoxOk 5
      ⟨1405, 1437, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_114 :
    m9sc_06bbb_odBoxOk 5
      ⟨1437, 1469, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_115 :
    m9sc_06bbb_odBoxOk 5
      ⟨1469, 1501, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_116 :
    m9sc_06bbb_odBoxOk 5
      ⟨1501, 1533, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_117 :
    m9sc_06bbb_odBoxOk 5
      ⟨1533, 1565, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_118 :
    m9sc_06bbb_odBoxOk 5
      ⟨1565, 1597, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_119 :
    m9sc_06bbb_odBoxOk 5
      ⟨1597, 1629, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_120 :
    m9sc_06bbb_odBoxOk 5
      ⟨1629, 1661, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_121 :
    m9sc_06bbb_odBoxOk 5
      ⟨1661, 1693, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_122 :
    m9sc_06bbb_odBoxOk 5
      ⟨1693, 1725, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_123 :
    m9sc_06bbb_odBoxOk 5
      ⟨1725, 1757, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_124 :
    m9sc_06bbb_odBoxOk 5
      ⟨1757, 1789, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_125 :
    m9sc_06bbb_odBoxOk 5
      ⟨1789, 1821, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_126 :
    m9sc_06bbb_odBoxOk 5
      ⟨1821, 1853, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_127 :
    m9sc_06bbb_odBoxOk 5
      ⟨1853, 1885, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_128 :
    m9sc_06bbb_odBoxOk 5
      ⟨1885, 1949, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_129 :
    m9sc_06bbb_odBoxOk 5
      ⟨1949, 2013, 128, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_130 :
    m9sc_06bbb_odBoxOk 5
      ⟨2013, 2077, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_131 :
    m9sc_06bbb_odBoxOk 5
      ⟨2077, 2141, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_132 :
    m9sc_06bbb_odBoxOk 5
      ⟨2141, 2205, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_133 :
    m9sc_06bbb_odBoxOk 5
      ⟨2205, 2269, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_134 :
    m9sc_06bbb_odBoxOk 5
      ⟨2269, 2333, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_135 :
    m9sc_06bbb_odBoxOk 5
      ⟨2333, 2397, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_136 :
    m9sc_06bbb_odBoxOk 5
      ⟨2397, 2461, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_137 :
    m9sc_06bbb_odBoxOk 5
      ⟨2461, 2525, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_138 :
    m9sc_06bbb_odBoxOk 5
      ⟨2525, 2589, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_139 :
    m9sc_06bbb_odBoxOk 5
      ⟨2589, 2653, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_140 :
    m9sc_06bbb_odBoxOk 5
      ⟨2653, 2717, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_141 :
    m9sc_06bbb_odBoxOk 5
      ⟨2717, 2781, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_142 :
    m9sc_06bbb_odBoxOk 5
      ⟨2781, 2845, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_143 :
    m9sc_06bbb_odBoxOk 5
      ⟨2845, 2909, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_144 :
    m9sc_06bbb_odBoxOk 5
      ⟨2909, 3037, 128, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_145 :
    m9sc_06bbb_odBoxOk 5
      ⟨3037, 3165, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_146 :
    m9sc_06bbb_odBoxOk 5
      ⟨3165, 3293, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_147 :
    m9sc_06bbb_odBoxOk 5
      ⟨3293, 3421, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_148 :
    m9sc_06bbb_odBoxOk 5
      ⟨3421, 3549, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_149 :
    m9sc_06bbb_odBoxOk 5
      ⟨3549, 3677, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_150 :
    m9sc_06bbb_odBoxOk 5
      ⟨3677, 3805, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_151 :
    m9sc_06bbb_odBoxOk 5
      ⟨3805, 3933, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_152 :
    m9sc_06bbb_odBoxOk 5
      ⟨3933, 4061, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_153 :
    m9sc_06bbb_odBoxOk 5
      ⟨4061, 4189, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_154 :
    m9sc_06bbb_odBoxOk 5
      ⟨4189, 4317, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_155 :
    m9sc_06bbb_odBoxOk 5
      ⟨4317, 4445, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_156 :
    m9sc_06bbb_odBoxOk 5
      ⟨4445, 4573, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_157 :
    m9sc_06bbb_odBoxOk 5
      ⟨4573, 4829, 128, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_158 :
    m9sc_06bbb_odBoxOk 5
      ⟨4829, 5085, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_159 :
    m9sc_06bbb_odBoxOk 5
      ⟨5085, 5341, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_160 :
    m9sc_06bbb_odBoxOk 5
      ⟨5341, 5597, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_161 :
    m9sc_06bbb_odBoxOk 5
      ⟨5597, 5853, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_162 :
    m9sc_06bbb_odBoxOk 5
      ⟨5853, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbb_pPos m9sc_06bbb_pNeg m9sc_06bbb_pPosCol m9sc_06bbb_pNegCol
      2067 2068 5509 5510 4000 5
      48 1
      891 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbb_pPos m9sc_06bbb_pNeg m9sc_06bbb_pPosCol m9sc_06bbb_pNegCol
      2067 2068 5509 5510 4000 5
      48 1
      6 1 (m9sc_06bbb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_59 <|
  hr
private theorem m9sc_06bbb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbb_pPos m9sc_06bbb_pNeg m9sc_06bbb_pPosCol m9sc_06bbb_pNegCol
      2067 2068 5509 5510 4000 5
      48 1
      1629 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbb_pPos m9sc_06bbb_pNeg m9sc_06bbb_pPosCol m9sc_06bbb_pNegCol
      2067 2068 5509 5510 4000 5
      48 1
      891 128 (m9sc_06bbb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_119 <|
  hr
private theorem m9sc_06bbb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbb_pPos m9sc_06bbb_pNeg m9sc_06bbb_pPosCol m9sc_06bbb_pNegCol
      2067 2068 5509 5510 4000 5
      48 1
      1629 128 m9sc_06bbb_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbb_od5_162 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_06bbb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbb_pPos m9sc_06bbb_pNeg m9sc_06bbb_pPosCol m9sc_06bbb_pNegCol
      2067 2068 5509 5510 4000 5
      48 1
      6 1 m9sc_06bbb_od5_boxes = true :=
  m9sc_06bbb_od5_ok_s0 <|
  m9sc_06bbb_od5_ok_s1 <|
  m9sc_06bbb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
