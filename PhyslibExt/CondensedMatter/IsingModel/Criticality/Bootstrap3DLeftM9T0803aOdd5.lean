/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0803aCore

/-!
# Mixed Odd Chunk 5 for `[0.515,0.5155]x[1.3995,1.4]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t08_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_03a_od5_0 :
    m9t08_03a_odBoxOk 5
      ⟨96, 97, 16, 54, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_1 :
    m9t08_03a_odBoxOk 5
      ⟨97, 98, 16, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_2 :
    m9t08_03a_odBoxOk 5
      ⟨196, 197, 32, 54, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_3 :
    m9t08_03a_odBoxOk 5
      ⟨197, 198, 32, 54, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_4 :
    m9t08_03a_odBoxOk 5
      ⟨198, 199, 32, 54, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_5 :
    m9t08_03a_odBoxOk 5
      ⟨199, 200, 32, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_6 :
    m9t08_03a_odBoxOk 5
      ⟨200, 201, 32, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_7 :
    m9t08_03a_odBoxOk 5
      ⟨201, 202, 32, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_8 :
    m9t08_03a_odBoxOk 5
      ⟨202, 203, 32, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_9 :
    m9t08_03a_odBoxOk 5
      ⟨203, 204, 32, 54, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_10 :
    m9t08_03a_odBoxOk 5
      ⟨408, 409, 64, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_11 :
    m9t08_03a_odBoxOk 5
      ⟨409, 410, 64, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_12 :
    m9t08_03a_odBoxOk 5
      ⟨410, 411, 64, 54, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_13 :
    m9t08_03a_odBoxOk 5
      ⟨411, 412, 64, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_14 :
    m9t08_03a_odBoxOk 5
      ⟨412, 413, 64, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_15 :
    m9t08_03a_odBoxOk 5
      ⟨413, 414, 64, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_16 :
    m9t08_03a_odBoxOk 5
      ⟨414, 415, 64, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_17 :
    m9t08_03a_odBoxOk 5
      ⟨415, 416, 64, 54, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_18 :
    m9t08_03a_odBoxOk 5
      ⟨832, 833, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_19 :
    m9t08_03a_odBoxOk 5
      ⟨833, 834, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_20 :
    m9t08_03a_odBoxOk 5
      ⟨834, 835, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_21 :
    m9t08_03a_odBoxOk 5
      ⟨835, 836, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_22 :
    m9t08_03a_odBoxOk 5
      ⟨836, 837, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_23 :
    m9t08_03a_odBoxOk 5
      ⟨837, 838, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_24 :
    m9t08_03a_odBoxOk 5
      ⟨838, 839, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_25 :
    m9t08_03a_odBoxOk 5
      ⟨839, 840, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_26 :
    m9t08_03a_odBoxOk 5
      ⟨840, 841, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_27 :
    m9t08_03a_odBoxOk 5
      ⟨841, 842, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_28 :
    m9t08_03a_odBoxOk 5
      ⟨842, 843, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_29 :
    m9t08_03a_odBoxOk 5
      ⟨843, 844, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_30 :
    m9t08_03a_odBoxOk 5
      ⟨844, 845, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_31 :
    m9t08_03a_odBoxOk 5
      ⟨845, 847, 128, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_32 :
    m9t08_03a_odBoxOk 5
      ⟨847, 849, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_33 :
    m9t08_03a_odBoxOk 5
      ⟨849, 851, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_34 :
    m9t08_03a_odBoxOk 5
      ⟨851, 853, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_35 :
    m9t08_03a_odBoxOk 5
      ⟨853, 855, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_36 :
    m9t08_03a_odBoxOk 5
      ⟨855, 857, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_37 :
    m9t08_03a_odBoxOk 5
      ⟨857, 859, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_38 :
    m9t08_03a_odBoxOk 5
      ⟨859, 861, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_39 :
    m9t08_03a_odBoxOk 5
      ⟨861, 863, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_40 :
    m9t08_03a_odBoxOk 5
      ⟨863, 865, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_41 :
    m9t08_03a_odBoxOk 5
      ⟨865, 867, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_42 :
    m9t08_03a_odBoxOk 5
      ⟨867, 869, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_43 :
    m9t08_03a_odBoxOk 5
      ⟨869, 871, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_44 :
    m9t08_03a_odBoxOk 5
      ⟨871, 873, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_45 :
    m9t08_03a_odBoxOk 5
      ⟨873, 875, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_46 :
    m9t08_03a_odBoxOk 5
      ⟨875, 877, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_47 :
    m9t08_03a_odBoxOk 5
      ⟨877, 879, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_48 :
    m9t08_03a_odBoxOk 5
      ⟨879, 881, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_49 :
    m9t08_03a_odBoxOk 5
      ⟨881, 883, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_50 :
    m9t08_03a_odBoxOk 5
      ⟨883, 885, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_51 :
    m9t08_03a_odBoxOk 5
      ⟨885, 887, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_52 :
    m9t08_03a_odBoxOk 5
      ⟨887, 889, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_53 :
    m9t08_03a_odBoxOk 5
      ⟨889, 891, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_54 :
    m9t08_03a_odBoxOk 5
      ⟨891, 893, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_55 :
    m9t08_03a_odBoxOk 5
      ⟨893, 895, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_56 :
    m9t08_03a_odBoxOk 5
      ⟨895, 897, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_57 :
    m9t08_03a_odBoxOk 5
      ⟨897, 899, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_58 :
    m9t08_03a_odBoxOk 5
      ⟨899, 901, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_59 :
    m9t08_03a_odBoxOk 5
      ⟨901, 903, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_60 :
    m9t08_03a_odBoxOk 5
      ⟨903, 905, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_61 :
    m9t08_03a_odBoxOk 5
      ⟨905, 907, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_62 :
    m9t08_03a_odBoxOk 5
      ⟨907, 909, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_63 :
    m9t08_03a_odBoxOk 5
      ⟨909, 911, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_64 :
    m9t08_03a_odBoxOk 5
      ⟨911, 913, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_65 :
    m9t08_03a_odBoxOk 5
      ⟨913, 915, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_66 :
    m9t08_03a_odBoxOk 5
      ⟨915, 917, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_67 :
    m9t08_03a_odBoxOk 5
      ⟨917, 919, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_68 :
    m9t08_03a_odBoxOk 5
      ⟨919, 921, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_69 :
    m9t08_03a_odBoxOk 5
      ⟨921, 923, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_70 :
    m9t08_03a_odBoxOk 5
      ⟨923, 925, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_71 :
    m9t08_03a_odBoxOk 5
      ⟨925, 927, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_72 :
    m9t08_03a_odBoxOk 5
      ⟨927, 929, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_73 :
    m9t08_03a_odBoxOk 5
      ⟨929, 931, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_74 :
    m9t08_03a_odBoxOk 5
      ⟨931, 933, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_75 :
    m9t08_03a_odBoxOk 5
      ⟨933, 935, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_76 :
    m9t08_03a_odBoxOk 5
      ⟨935, 937, 128, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_77 :
    m9t08_03a_odBoxOk 5
      ⟨937, 939, 128, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_78 :
    m9t08_03a_odBoxOk 5
      ⟨939, 943, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_79 :
    m9t08_03a_odBoxOk 5
      ⟨943, 947, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_80 :
    m9t08_03a_odBoxOk 5
      ⟨947, 951, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_81 :
    m9t08_03a_odBoxOk 5
      ⟨951, 955, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_82 :
    m9t08_03a_odBoxOk 5
      ⟨955, 959, 128, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_83 :
    m9t08_03a_odBoxOk 5
      ⟨959, 963, 128, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_84 :
    m9t08_03a_odBoxOk 5
      ⟨963, 967, 128, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_85 :
    m9t08_03a_odBoxOk 5
      ⟨967, 971, 128, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_86 :
    m9t08_03a_odBoxOk 5
      ⟨971, 975, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_87 :
    m9t08_03a_odBoxOk 5
      ⟨975, 979, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_88 :
    m9t08_03a_odBoxOk 5
      ⟨979, 983, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_89 :
    m9t08_03a_odBoxOk 5
      ⟨983, 987, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_90 :
    m9t08_03a_odBoxOk 5
      ⟨987, 991, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_91 :
    m9t08_03a_odBoxOk 5
      ⟨991, 995, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_92 :
    m9t08_03a_odBoxOk 5
      ⟨995, 1003, 128, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_93 :
    m9t08_03a_odBoxOk 5
      ⟨1003, 1011, 128, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_94 :
    m9t08_03a_odBoxOk 5
      ⟨1011, 1019, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_95 :
    m9t08_03a_odBoxOk 5
      ⟨1019, 1027, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_96 :
    m9t08_03a_odBoxOk 5
      ⟨1027, 1035, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_97 :
    m9t08_03a_odBoxOk 5
      ⟨1035, 1043, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_98 :
    m9t08_03a_odBoxOk 5
      ⟨1043, 1051, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_99 :
    m9t08_03a_odBoxOk 5
      ⟨1051, 1059, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_100 :
    m9t08_03a_odBoxOk 5
      ⟨1059, 1067, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_101 :
    m9t08_03a_odBoxOk 5
      ⟨1067, 1075, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_102 :
    m9t08_03a_odBoxOk 5
      ⟨1075, 1083, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_103 :
    m9t08_03a_odBoxOk 5
      ⟨1083, 1091, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_104 :
    m9t08_03a_odBoxOk 5
      ⟨1091, 1099, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_105 :
    m9t08_03a_odBoxOk 5
      ⟨1099, 1107, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_106 :
    m9t08_03a_odBoxOk 5
      ⟨1107, 1115, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_107 :
    m9t08_03a_odBoxOk 5
      ⟨1115, 1123, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_108 :
    m9t08_03a_odBoxOk 5
      ⟨1123, 1139, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_109 :
    m9t08_03a_odBoxOk 5
      ⟨1139, 1155, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_110 :
    m9t08_03a_odBoxOk 5
      ⟨1155, 1171, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_111 :
    m9t08_03a_odBoxOk 5
      ⟨1171, 1187, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_112 :
    m9t08_03a_odBoxOk 5
      ⟨1187, 1203, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_113 :
    m9t08_03a_odBoxOk 5
      ⟨1203, 1219, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_114 :
    m9t08_03a_odBoxOk 5
      ⟨1219, 1235, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_115 :
    m9t08_03a_odBoxOk 5
      ⟨1235, 1251, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_116 :
    m9t08_03a_odBoxOk 5
      ⟨1251, 1267, 128, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_117 :
    m9t08_03a_odBoxOk 5
      ⟨1267, 1283, 128, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_118 :
    m9t08_03a_odBoxOk 5
      ⟨1283, 1299, 128, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_119 :
    m9t08_03a_odBoxOk 5
      ⟨1299, 1315, 128, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_120 :
    m9t08_03a_odBoxOk 5
      ⟨1315, 1331, 128, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_121 :
    m9t08_03a_odBoxOk 5
      ⟨1331, 1347, 128, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_122 :
    m9t08_03a_odBoxOk 5
      ⟨1347, 1363, 128, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_123 :
    m9t08_03a_odBoxOk 5
      ⟨1363, 1379, 128, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_124 :
    m9t08_03a_odBoxOk 5
      ⟨1379, 1395, 128, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_125 :
    m9t08_03a_odBoxOk 5
      ⟨1395, 1411, 128, 50, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_126 :
    m9t08_03a_odBoxOk 5
      ⟨1411, 1427, 128, 49, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_127 :
    m9t08_03a_odBoxOk 5
      ⟨1427, 1443, 128, 49, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_128 :
    m9t08_03a_odBoxOk 5
      ⟨1443, 1459, 128, 49, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_129 :
    m9t08_03a_odBoxOk 5
      ⟨1459, 1475, 128, 49, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_130 :
    m9t08_03a_odBoxOk 5
      ⟨1475, 1491, 128, 49, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_131 :
    m9t08_03a_odBoxOk 5
      ⟨1491, 1523, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_132 :
    m9t08_03a_odBoxOk 5
      ⟨1523, 1555, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_133 :
    m9t08_03a_odBoxOk 5
      ⟨1555, 1587, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_134 :
    m9t08_03a_odBoxOk 5
      ⟨1587, 1619, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_135 :
    m9t08_03a_odBoxOk 5
      ⟨1619, 1651, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_136 :
    m9t08_03a_odBoxOk 5
      ⟨1651, 1683, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_137 :
    m9t08_03a_odBoxOk 5
      ⟨1683, 1715, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_138 :
    m9t08_03a_odBoxOk 5
      ⟨1715, 1747, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_139 :
    m9t08_03a_odBoxOk 5
      ⟨1747, 1779, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_140 :
    m9t08_03a_odBoxOk 5
      ⟨1779, 1811, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_141 :
    m9t08_03a_odBoxOk 5
      ⟨1811, 1843, 128, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_142 :
    m9t08_03a_odBoxOk 5
      ⟨1843, 1875, 128, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_143 :
    m9t08_03a_odBoxOk 5
      ⟨1875, 1907, 128, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_144 :
    m9t08_03a_odBoxOk 5
      ⟨1907, 1939, 128, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_145 :
    m9t08_03a_odBoxOk 5
      ⟨1939, 1971, 128, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_146 :
    m9t08_03a_odBoxOk 5
      ⟨1971, 2003, 128, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_147 :
    m9t08_03a_odBoxOk 5
      ⟨2003, 2035, 128, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_148 :
    m9t08_03a_odBoxOk 5
      ⟨2035, 2067, 128, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_149 :
    m9t08_03a_odBoxOk 5
      ⟨2067, 2099, 128, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_150 :
    m9t08_03a_odBoxOk 5
      ⟨2099, 2131, 128, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_151 :
    m9t08_03a_odBoxOk 5
      ⟨2131, 2195, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_152 :
    m9t08_03a_odBoxOk 5
      ⟨2195, 2259, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_153 :
    m9t08_03a_odBoxOk 5
      ⟨2259, 2323, 128, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_154 :
    m9t08_03a_odBoxOk 5
      ⟨2323, 2387, 128, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_155 :
    m9t08_03a_odBoxOk 5
      ⟨2387, 2451, 128, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_156 :
    m9t08_03a_odBoxOk 5
      ⟨2451, 2515, 128, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_157 :
    m9t08_03a_odBoxOk 5
      ⟨2515, 2579, 128, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_158 :
    m9t08_03a_odBoxOk 5
      ⟨2579, 2643, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_159 :
    m9t08_03a_odBoxOk 5
      ⟨2643, 2707, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_160 :
    m9t08_03a_odBoxOk 5
      ⟨2707, 2771, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_161 :
    m9t08_03a_odBoxOk 5
      ⟨2771, 2835, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_162 :
    m9t08_03a_odBoxOk 5
      ⟨2835, 2899, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_163 :
    m9t08_03a_odBoxOk 5
      ⟨2899, 2963, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_164 :
    m9t08_03a_odBoxOk 5
      ⟨2963, 3027, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_165 :
    m9t08_03a_odBoxOk 5
      ⟨3027, 3155, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_166 :
    m9t08_03a_odBoxOk 5
      ⟨3155, 3283, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_167 :
    m9t08_03a_odBoxOk 5
      ⟨3283, 3411, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_168 :
    m9t08_03a_odBoxOk 5
      ⟨3411, 3539, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_169 :
    m9t08_03a_odBoxOk 5
      ⟨3539, 3667, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_170 :
    m9t08_03a_odBoxOk 5
      ⟨3667, 3795, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_171 :
    m9t08_03a_odBoxOk 5
      ⟨3795, 3923, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_172 :
    m9t08_03a_odBoxOk 5
      ⟨3923, 4051, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_173 :
    m9t08_03a_odBoxOk 5
      ⟨4051, 4179, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_174 :
    m9t08_03a_odBoxOk 5
      ⟨4179, 4307, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_175 :
    m9t08_03a_odBoxOk 5
      ⟨4307, 4435, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_176 :
    m9t08_03a_odBoxOk 5
      ⟨4435, 4563, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_177 :
    m9t08_03a_odBoxOk 5
      ⟨4563, 4691, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_178 :
    m9t08_03a_odBoxOk 5
      ⟨4691, 4819, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_179 :
    m9t08_03a_odBoxOk 5
      ⟨4819, 5075, 128, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_180 :
    m9t08_03a_odBoxOk 5
      ⟨5075, 5331, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_181 :
    m9t08_03a_odBoxOk 5
      ⟨5331, 5587, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_182 :
    m9t08_03a_odBoxOk 5
      ⟨5587, 5843, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_183 :
    m9t08_03a_odBoxOk 5
      ⟨5843, 6099, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_184 :
    m9t08_03a_odBoxOk 5
      ⟨6099, 6355, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_185 :
    m9t08_03a_odBoxOk 5
      ⟨6355, 6611, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_186 :
    m9t08_03a_odBoxOk 5
      ⟨6611, 6867, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_187 :
    m9t08_03a_odBoxOk 5
      ⟨6867, 7123, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_188 :
    m9t08_03a_odBoxOk 5
      ⟨7123, 7379, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_189 :
    m9t08_03a_odBoxOk 5
      ⟨7379, 7680, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_03a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 5
      60 1
      903 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 5
      60 1
      6 1 (m9t08_03a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_59 <|
  hr
private theorem m9t08_03a_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 5
      60 1
      1315 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 5
      60 1
      903 128 (m9t08_03a_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_119 <|
  hr
private theorem m9t08_03a_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 5
      60 1
      5075 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 5
      60 1
      1315 128 (m9t08_03a_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_179 <|
  hr
private theorem m9t08_03a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 5
      60 1
      5075 128 m9t08_03a_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_od5_189 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_03a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_pPos m9t08_03a_pNeg m9t08_03a_pPosCol m9t08_03a_pNegCol
      1030 1031 2799 2800 2000 5
      60 1
      6 1 m9t08_03a_od5_boxes = true :=
  m9t08_03a_od5_ok_s0 <|
  m9t08_03a_od5_ok_s1 <|
  m9t08_03a_od5_ok_s2 <|
  m9t08_03a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
