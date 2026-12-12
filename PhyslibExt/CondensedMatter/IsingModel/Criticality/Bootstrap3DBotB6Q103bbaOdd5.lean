/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbaCore

/-!
# Mixed Odd Chunk 5 for `[0.518225,0.5184]x[1.396,1.39625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6q1_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bba_od5_0 :
    b6q1_03bba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_1 :
    b6q1_03bba_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_2 :
    b6q1_03bba_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_3 :
    b6q1_03bba_odBoxOk 5
      ⟨99, 100, 16, 42, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_4 :
    b6q1_03bba_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_5 :
    b6q1_03bba_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_6 :
    b6q1_03bba_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_7 :
    b6q1_03bba_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_8 :
    b6q1_03bba_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_9 :
    b6q1_03bba_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_10 :
    b6q1_03bba_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_11 :
    b6q1_03bba_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_12 :
    b6q1_03bba_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_13 :
    b6q1_03bba_odBoxOk 5
      ⟨413, 414, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_14 :
    b6q1_03bba_odBoxOk 5
      ⟨414, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_15 :
    b6q1_03bba_odBoxOk 5
      ⟨830, 831, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_16 :
    b6q1_03bba_odBoxOk 5
      ⟨831, 832, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_17 :
    b6q1_03bba_odBoxOk 5
      ⟨832, 833, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_18 :
    b6q1_03bba_odBoxOk 5
      ⟨833, 834, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_19 :
    b6q1_03bba_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_20 :
    b6q1_03bba_odBoxOk 5
      ⟨835, 836, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_21 :
    b6q1_03bba_odBoxOk 5
      ⟨836, 837, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_22 :
    b6q1_03bba_odBoxOk 5
      ⟨837, 838, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_23 :
    b6q1_03bba_odBoxOk 5
      ⟨838, 839, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_24 :
    b6q1_03bba_odBoxOk 5
      ⟨839, 840, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_25 :
    b6q1_03bba_odBoxOk 5
      ⟨840, 841, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_26 :
    b6q1_03bba_odBoxOk 5
      ⟨841, 842, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_27 :
    b6q1_03bba_odBoxOk 5
      ⟨842, 843, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_28 :
    b6q1_03bba_odBoxOk 5
      ⟨843, 844, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_29 :
    b6q1_03bba_odBoxOk 5
      ⟨844, 845, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_30 :
    b6q1_03bba_odBoxOk 5
      ⟨845, 846, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_31 :
    b6q1_03bba_odBoxOk 5
      ⟨846, 847, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_32 :
    b6q1_03bba_odBoxOk 5
      ⟨847, 848, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_33 :
    b6q1_03bba_odBoxOk 5
      ⟨848, 849, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_34 :
    b6q1_03bba_odBoxOk 5
      ⟨849, 850, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_35 :
    b6q1_03bba_odBoxOk 5
      ⟨850, 851, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_36 :
    b6q1_03bba_odBoxOk 5
      ⟨851, 852, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_37 :
    b6q1_03bba_odBoxOk 5
      ⟨852, 853, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_38 :
    b6q1_03bba_odBoxOk 5
      ⟨853, 854, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_39 :
    b6q1_03bba_odBoxOk 5
      ⟨854, 855, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_40 :
    b6q1_03bba_odBoxOk 5
      ⟨855, 856, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_41 :
    b6q1_03bba_odBoxOk 5
      ⟨856, 857, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_42 :
    b6q1_03bba_odBoxOk 5
      ⟨857, 859, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_43 :
    b6q1_03bba_odBoxOk 5
      ⟨859, 861, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_44 :
    b6q1_03bba_odBoxOk 5
      ⟨861, 863, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_45 :
    b6q1_03bba_odBoxOk 5
      ⟨863, 865, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_46 :
    b6q1_03bba_odBoxOk 5
      ⟨865, 867, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_47 :
    b6q1_03bba_odBoxOk 5
      ⟨867, 869, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_48 :
    b6q1_03bba_odBoxOk 5
      ⟨869, 871, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_49 :
    b6q1_03bba_odBoxOk 5
      ⟨871, 873, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_50 :
    b6q1_03bba_odBoxOk 5
      ⟨873, 875, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_51 :
    b6q1_03bba_odBoxOk 5
      ⟨875, 877, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_52 :
    b6q1_03bba_odBoxOk 5
      ⟨877, 879, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_53 :
    b6q1_03bba_odBoxOk 5
      ⟨879, 880, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_54 :
    b6q1_03bba_odBoxOk 5
      ⟨880, 881, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_55 :
    b6q1_03bba_odBoxOk 5
      ⟨881, 882, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_56 :
    b6q1_03bba_odBoxOk 5
      ⟨882, 883, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_57 :
    b6q1_03bba_odBoxOk 5
      ⟨883, 884, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_58 :
    b6q1_03bba_odBoxOk 5
      ⟨884, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_59 :
    b6q1_03bba_odBoxOk 5
      ⟨885, 886, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_60 :
    b6q1_03bba_odBoxOk 5
      ⟨886, 887, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_61 :
    b6q1_03bba_odBoxOk 5
      ⟨887, 888, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_62 :
    b6q1_03bba_odBoxOk 5
      ⟨888, 889, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_63 :
    b6q1_03bba_odBoxOk 5
      ⟨889, 890, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_64 :
    b6q1_03bba_odBoxOk 5
      ⟨890, 891, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_65 :
    b6q1_03bba_odBoxOk 5
      ⟨891, 892, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_66 :
    b6q1_03bba_odBoxOk 5
      ⟨892, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_67 :
    b6q1_03bba_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_68 :
    b6q1_03bba_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_69 :
    b6q1_03bba_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_70 :
    b6q1_03bba_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_71 :
    b6q1_03bba_odBoxOk 5
      ⟨897, 898, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_72 :
    b6q1_03bba_odBoxOk 5
      ⟨898, 899, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_73 :
    b6q1_03bba_odBoxOk 5
      ⟨899, 900, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_74 :
    b6q1_03bba_odBoxOk 5
      ⟨900, 901, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_75 :
    b6q1_03bba_odBoxOk 5
      ⟨901, 902, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_76 :
    b6q1_03bba_odBoxOk 5
      ⟨902, 903, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_77 :
    b6q1_03bba_odBoxOk 5
      ⟨903, 904, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_78 :
    b6q1_03bba_odBoxOk 5
      ⟨904, 905, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_79 :
    b6q1_03bba_odBoxOk 5
      ⟨905, 906, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_80 :
    b6q1_03bba_odBoxOk 5
      ⟨906, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_81 :
    b6q1_03bba_odBoxOk 5
      ⟨907, 909, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_82 :
    b6q1_03bba_odBoxOk 5
      ⟨909, 911, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_83 :
    b6q1_03bba_odBoxOk 5
      ⟨911, 913, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_84 :
    b6q1_03bba_odBoxOk 5
      ⟨913, 915, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_85 :
    b6q1_03bba_odBoxOk 5
      ⟨915, 917, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_86 :
    b6q1_03bba_odBoxOk 5
      ⟨917, 919, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_87 :
    b6q1_03bba_odBoxOk 5
      ⟨919, 921, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_88 :
    b6q1_03bba_odBoxOk 5
      ⟨921, 923, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_89 :
    b6q1_03bba_odBoxOk 5
      ⟨923, 925, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_90 :
    b6q1_03bba_odBoxOk 5
      ⟨925, 929, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_91 :
    b6q1_03bba_odBoxOk 5
      ⟨929, 933, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_92 :
    b6q1_03bba_odBoxOk 5
      ⟨933, 937, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_93 :
    b6q1_03bba_odBoxOk 5
      ⟨937, 941, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_94 :
    b6q1_03bba_odBoxOk 5
      ⟨941, 945, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_95 :
    b6q1_03bba_odBoxOk 5
      ⟨945, 949, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_96 :
    b6q1_03bba_odBoxOk 5
      ⟨949, 953, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_97 :
    b6q1_03bba_odBoxOk 5
      ⟨953, 957, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_98 :
    b6q1_03bba_odBoxOk 5
      ⟨957, 961, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_99 :
    b6q1_03bba_odBoxOk 5
      ⟨961, 969, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_100 :
    b6q1_03bba_odBoxOk 5
      ⟨969, 977, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_101 :
    b6q1_03bba_odBoxOk 5
      ⟨977, 985, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_102 :
    b6q1_03bba_odBoxOk 5
      ⟨985, 993, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_103 :
    b6q1_03bba_odBoxOk 5
      ⟨993, 1001, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_104 :
    b6q1_03bba_odBoxOk 5
      ⟨1001, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_105 :
    b6q1_03bba_odBoxOk 5
      ⟨1009, 1017, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_106 :
    b6q1_03bba_odBoxOk 5
      ⟨1017, 1025, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_107 :
    b6q1_03bba_odBoxOk 5
      ⟨1025, 1033, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_108 :
    b6q1_03bba_odBoxOk 5
      ⟨1033, 1041, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_109 :
    b6q1_03bba_odBoxOk 5
      ⟨1041, 1057, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_110 :
    b6q1_03bba_odBoxOk 5
      ⟨1057, 1073, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_111 :
    b6q1_03bba_odBoxOk 5
      ⟨1073, 1089, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_112 :
    b6q1_03bba_odBoxOk 5
      ⟨1089, 1105, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_113 :
    b6q1_03bba_odBoxOk 5
      ⟨1105, 1121, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_114 :
    b6q1_03bba_odBoxOk 5
      ⟨1121, 1137, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_115 :
    b6q1_03bba_odBoxOk 5
      ⟨1137, 1153, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_116 :
    b6q1_03bba_odBoxOk 5
      ⟨1153, 1169, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_117 :
    b6q1_03bba_odBoxOk 5
      ⟨1169, 1185, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_118 :
    b6q1_03bba_odBoxOk 5
      ⟨1185, 1201, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_119 :
    b6q1_03bba_odBoxOk 5
      ⟨1201, 1217, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_120 :
    b6q1_03bba_odBoxOk 5
      ⟨1217, 1249, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_121 :
    b6q1_03bba_odBoxOk 5
      ⟨1249, 1281, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_122 :
    b6q1_03bba_odBoxOk 5
      ⟨1281, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_123 :
    b6q1_03bba_odBoxOk 5
      ⟨1313, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_124 :
    b6q1_03bba_odBoxOk 5
      ⟨1345, 1377, 128, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_125 :
    b6q1_03bba_odBoxOk 5
      ⟨1377, 1409, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_126 :
    b6q1_03bba_odBoxOk 5
      ⟨1409, 1441, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_127 :
    b6q1_03bba_odBoxOk 5
      ⟨1441, 1473, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_128 :
    b6q1_03bba_odBoxOk 5
      ⟨1473, 1505, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_129 :
    b6q1_03bba_odBoxOk 5
      ⟨1505, 1537, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_130 :
    b6q1_03bba_odBoxOk 5
      ⟨1537, 1569, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_131 :
    b6q1_03bba_odBoxOk 5
      ⟨1569, 1601, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_132 :
    b6q1_03bba_odBoxOk 5
      ⟨1601, 1633, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_133 :
    b6q1_03bba_odBoxOk 5
      ⟨1633, 1665, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_134 :
    b6q1_03bba_odBoxOk 5
      ⟨1665, 1697, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_135 :
    b6q1_03bba_odBoxOk 5
      ⟨1697, 1761, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_136 :
    b6q1_03bba_odBoxOk 5
      ⟨1761, 1825, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_137 :
    b6q1_03bba_odBoxOk 5
      ⟨1825, 1889, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_138 :
    b6q1_03bba_odBoxOk 5
      ⟨1889, 1953, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_139 :
    b6q1_03bba_odBoxOk 5
      ⟨1953, 2017, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_140 :
    b6q1_03bba_odBoxOk 5
      ⟨2017, 2081, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_141 :
    b6q1_03bba_odBoxOk 5
      ⟨2081, 2145, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_142 :
    b6q1_03bba_odBoxOk 5
      ⟨2145, 2209, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_143 :
    b6q1_03bba_odBoxOk 5
      ⟨2209, 2273, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_144 :
    b6q1_03bba_odBoxOk 5
      ⟨2273, 2337, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_145 :
    b6q1_03bba_odBoxOk 5
      ⟨2337, 2401, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_146 :
    b6q1_03bba_odBoxOk 5
      ⟨2401, 2465, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_147 :
    b6q1_03bba_odBoxOk 5
      ⟨2465, 2529, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_148 :
    b6q1_03bba_odBoxOk 5
      ⟨2529, 2593, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_149 :
    b6q1_03bba_odBoxOk 5
      ⟨2593, 2657, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_150 :
    b6q1_03bba_odBoxOk 5
      ⟨2657, 2721, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_151 :
    b6q1_03bba_odBoxOk 5
      ⟨2721, 2785, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_152 :
    b6q1_03bba_odBoxOk 5
      ⟨2785, 2913, 128, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_153 :
    b6q1_03bba_odBoxOk 5
      ⟨2913, 3041, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_154 :
    b6q1_03bba_odBoxOk 5
      ⟨3041, 3169, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_155 :
    b6q1_03bba_odBoxOk 5
      ⟨3169, 3297, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_156 :
    b6q1_03bba_odBoxOk 5
      ⟨3297, 3425, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_157 :
    b6q1_03bba_odBoxOk 5
      ⟨3425, 3553, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_158 :
    b6q1_03bba_odBoxOk 5
      ⟨3553, 3681, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_159 :
    b6q1_03bba_odBoxOk 5
      ⟨3681, 3809, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_160 :
    b6q1_03bba_odBoxOk 5
      ⟨3809, 3937, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_161 :
    b6q1_03bba_odBoxOk 5
      ⟨3937, 4065, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_162 :
    b6q1_03bba_odBoxOk 5
      ⟨4065, 4193, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_163 :
    b6q1_03bba_odBoxOk 5
      ⟨4193, 4321, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_164 :
    b6q1_03bba_odBoxOk 5
      ⟨4321, 4449, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_165 :
    b6q1_03bba_odBoxOk 5
      ⟨4449, 4577, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_166 :
    b6q1_03bba_odBoxOk 5
      ⟨4577, 4705, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_167 :
    b6q1_03bba_odBoxOk 5
      ⟨4705, 4833, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_168 :
    b6q1_03bba_odBoxOk 5
      ⟨4833, 5089, 128, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_169 :
    b6q1_03bba_odBoxOk 5
      ⟨5089, 5345, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_170 :
    b6q1_03bba_odBoxOk 5
      ⟨5345, 5601, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_171 :
    b6q1_03bba_odBoxOk 5
      ⟨5601, 5857, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_172 :
    b6q1_03bba_odBoxOk 5
      ⟨5857, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 5
      48 1
      886 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 5
      48 1
      6 1 (b6q1_03bba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_59 <|
  hr
private theorem b6q1_03bba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 5
      48 1
      1217 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 5
      48 1
      886 128 (b6q1_03bba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_119 <|
  hr
private theorem b6q1_03bba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 5
      48 1
      1217 128 b6q1_03bba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od5_172 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03bba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 5
      48 1
      6 1 b6q1_03bba_od5_boxes = true :=
  b6q1_03bba_od5_ok_s0 <|
  b6q1_03bba_od5_ok_s1 <|
  b6q1_03bba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
