/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q00aCore

/-!
# Mixed Odd Chunk 5 for `[0.515,0.5155]x[1.3975,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t07q_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_00a_od5_0 :
    m9t07q_00a_odBoxOk 5
      ⟨96, 97, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_1 :
    m9t07q_00a_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_2 :
    m9t07q_00a_odBoxOk 5
      ⟨98, 99, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_3 :
    m9t07q_00a_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_4 :
    m9t07q_00a_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_5 :
    m9t07q_00a_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_6 :
    m9t07q_00a_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_7 :
    m9t07q_00a_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_8 :
    m9t07q_00a_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_9 :
    m9t07q_00a_odBoxOk 5
      ⟨204, 205, 32, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_10 :
    m9t07q_00a_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_11 :
    m9t07q_00a_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_12 :
    m9t07q_00a_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_13 :
    m9t07q_00a_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_14 :
    m9t07q_00a_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_15 :
    m9t07q_00a_odBoxOk 5
      ⟨415, 416, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_16 :
    m9t07q_00a_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_17 :
    m9t07q_00a_odBoxOk 5
      ⟨833, 834, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_18 :
    m9t07q_00a_odBoxOk 5
      ⟨834, 835, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_19 :
    m9t07q_00a_odBoxOk 5
      ⟨835, 836, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_20 :
    m9t07q_00a_odBoxOk 5
      ⟨836, 837, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_21 :
    m9t07q_00a_odBoxOk 5
      ⟨837, 838, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_22 :
    m9t07q_00a_odBoxOk 5
      ⟨838, 839, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_23 :
    m9t07q_00a_odBoxOk 5
      ⟨839, 840, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_24 :
    m9t07q_00a_odBoxOk 5
      ⟨840, 841, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_25 :
    m9t07q_00a_odBoxOk 5
      ⟨841, 842, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_26 :
    m9t07q_00a_odBoxOk 5
      ⟨842, 843, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_27 :
    m9t07q_00a_odBoxOk 5
      ⟨843, 844, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_28 :
    m9t07q_00a_odBoxOk 5
      ⟨844, 845, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_29 :
    m9t07q_00a_odBoxOk 5
      ⟨845, 846, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_30 :
    m9t07q_00a_odBoxOk 5
      ⟨846, 847, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_31 :
    m9t07q_00a_odBoxOk 5
      ⟨847, 848, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_32 :
    m9t07q_00a_odBoxOk 5
      ⟨848, 849, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_33 :
    m9t07q_00a_odBoxOk 5
      ⟨849, 850, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_34 :
    m9t07q_00a_odBoxOk 5
      ⟨850, 851, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_35 :
    m9t07q_00a_odBoxOk 5
      ⟨851, 852, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_36 :
    m9t07q_00a_odBoxOk 5
      ⟨852, 853, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_37 :
    m9t07q_00a_odBoxOk 5
      ⟨853, 854, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_38 :
    m9t07q_00a_odBoxOk 5
      ⟨854, 855, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_39 :
    m9t07q_00a_odBoxOk 5
      ⟨855, 856, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_40 :
    m9t07q_00a_odBoxOk 5
      ⟨856, 857, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_41 :
    m9t07q_00a_odBoxOk 5
      ⟨857, 858, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_42 :
    m9t07q_00a_odBoxOk 5
      ⟨858, 859, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_43 :
    m9t07q_00a_odBoxOk 5
      ⟨859, 860, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_44 :
    m9t07q_00a_odBoxOk 5
      ⟨860, 861, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_45 :
    m9t07q_00a_odBoxOk 5
      ⟨861, 862, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_46 :
    m9t07q_00a_odBoxOk 5
      ⟨862, 863, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_47 :
    m9t07q_00a_odBoxOk 5
      ⟨863, 864, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_48 :
    m9t07q_00a_odBoxOk 5
      ⟨864, 865, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_49 :
    m9t07q_00a_odBoxOk 5
      ⟨865, 866, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_50 :
    m9t07q_00a_odBoxOk 5
      ⟨866, 867, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_51 :
    m9t07q_00a_odBoxOk 5
      ⟨867, 869, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_52 :
    m9t07q_00a_odBoxOk 5
      ⟨869, 871, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_53 :
    m9t07q_00a_odBoxOk 5
      ⟨871, 873, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_54 :
    m9t07q_00a_odBoxOk 5
      ⟨873, 875, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_55 :
    m9t07q_00a_odBoxOk 5
      ⟨875, 877, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_56 :
    m9t07q_00a_odBoxOk 5
      ⟨877, 879, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_57 :
    m9t07q_00a_odBoxOk 5
      ⟨879, 881, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_58 :
    m9t07q_00a_odBoxOk 5
      ⟨881, 883, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_59 :
    m9t07q_00a_odBoxOk 5
      ⟨883, 884, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_60 :
    m9t07q_00a_odBoxOk 5
      ⟨884, 885, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_61 :
    m9t07q_00a_odBoxOk 5
      ⟨885, 886, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_62 :
    m9t07q_00a_odBoxOk 5
      ⟨886, 887, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_63 :
    m9t07q_00a_odBoxOk 5
      ⟨887, 888, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_64 :
    m9t07q_00a_odBoxOk 5
      ⟨888, 889, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_65 :
    m9t07q_00a_odBoxOk 5
      ⟨889, 890, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_66 :
    m9t07q_00a_odBoxOk 5
      ⟨890, 891, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_67 :
    m9t07q_00a_odBoxOk 5
      ⟨891, 892, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_68 :
    m9t07q_00a_odBoxOk 5
      ⟨892, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_69 :
    m9t07q_00a_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_70 :
    m9t07q_00a_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_71 :
    m9t07q_00a_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_72 :
    m9t07q_00a_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_73 :
    m9t07q_00a_odBoxOk 5
      ⟨897, 898, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_74 :
    m9t07q_00a_odBoxOk 5
      ⟨898, 899, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_75 :
    m9t07q_00a_odBoxOk 5
      ⟨899, 900, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_76 :
    m9t07q_00a_odBoxOk 5
      ⟨900, 901, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_77 :
    m9t07q_00a_odBoxOk 5
      ⟨901, 902, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_78 :
    m9t07q_00a_odBoxOk 5
      ⟨902, 903, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_79 :
    m9t07q_00a_odBoxOk 5
      ⟨903, 904, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_80 :
    m9t07q_00a_odBoxOk 5
      ⟨904, 905, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_81 :
    m9t07q_00a_odBoxOk 5
      ⟨905, 906, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_82 :
    m9t07q_00a_odBoxOk 5
      ⟨906, 907, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_83 :
    m9t07q_00a_odBoxOk 5
      ⟨907, 908, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_84 :
    m9t07q_00a_odBoxOk 5
      ⟨908, 909, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_85 :
    m9t07q_00a_odBoxOk 5
      ⟨909, 911, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_86 :
    m9t07q_00a_odBoxOk 5
      ⟨911, 913, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_87 :
    m9t07q_00a_odBoxOk 5
      ⟨913, 915, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_88 :
    m9t07q_00a_odBoxOk 5
      ⟨915, 917, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_89 :
    m9t07q_00a_odBoxOk 5
      ⟨917, 919, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_90 :
    m9t07q_00a_odBoxOk 5
      ⟨919, 921, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_91 :
    m9t07q_00a_odBoxOk 5
      ⟨921, 923, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_92 :
    m9t07q_00a_odBoxOk 5
      ⟨923, 925, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_93 :
    m9t07q_00a_odBoxOk 5
      ⟨925, 927, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_94 :
    m9t07q_00a_odBoxOk 5
      ⟨927, 929, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_95 :
    m9t07q_00a_odBoxOk 5
      ⟨929, 931, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_96 :
    m9t07q_00a_odBoxOk 5
      ⟨931, 933, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_97 :
    m9t07q_00a_odBoxOk 5
      ⟨933, 935, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_98 :
    m9t07q_00a_odBoxOk 5
      ⟨935, 937, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_99 :
    m9t07q_00a_odBoxOk 5
      ⟨937, 939, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_100 :
    m9t07q_00a_odBoxOk 5
      ⟨939, 941, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_101 :
    m9t07q_00a_odBoxOk 5
      ⟨941, 943, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_102 :
    m9t07q_00a_odBoxOk 5
      ⟨943, 947, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_103 :
    m9t07q_00a_odBoxOk 5
      ⟨947, 951, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_104 :
    m9t07q_00a_odBoxOk 5
      ⟨951, 955, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_105 :
    m9t07q_00a_odBoxOk 5
      ⟨955, 959, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_106 :
    m9t07q_00a_odBoxOk 5
      ⟨959, 963, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_107 :
    m9t07q_00a_odBoxOk 5
      ⟨963, 967, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_108 :
    m9t07q_00a_odBoxOk 5
      ⟨967, 971, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_109 :
    m9t07q_00a_odBoxOk 5
      ⟨971, 975, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_110 :
    m9t07q_00a_odBoxOk 5
      ⟨975, 979, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_111 :
    m9t07q_00a_odBoxOk 5
      ⟨979, 983, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_112 :
    m9t07q_00a_odBoxOk 5
      ⟨983, 987, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_113 :
    m9t07q_00a_odBoxOk 5
      ⟨987, 991, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_114 :
    m9t07q_00a_odBoxOk 5
      ⟨991, 995, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_115 :
    m9t07q_00a_odBoxOk 5
      ⟨995, 1003, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_116 :
    m9t07q_00a_odBoxOk 5
      ⟨1003, 1011, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_117 :
    m9t07q_00a_odBoxOk 5
      ⟨1011, 1019, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_118 :
    m9t07q_00a_odBoxOk 5
      ⟨1019, 1027, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_119 :
    m9t07q_00a_odBoxOk 5
      ⟨1027, 1035, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_120 :
    m9t07q_00a_odBoxOk 5
      ⟨1035, 1043, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_121 :
    m9t07q_00a_odBoxOk 5
      ⟨1043, 1051, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_122 :
    m9t07q_00a_odBoxOk 5
      ⟨1051, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_123 :
    m9t07q_00a_odBoxOk 5
      ⟨1059, 1067, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_124 :
    m9t07q_00a_odBoxOk 5
      ⟨1067, 1075, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_125 :
    m9t07q_00a_odBoxOk 5
      ⟨1075, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_126 :
    m9t07q_00a_odBoxOk 5
      ⟨1083, 1091, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_127 :
    m9t07q_00a_odBoxOk 5
      ⟨1091, 1099, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_128 :
    m9t07q_00a_odBoxOk 5
      ⟨1099, 1115, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_129 :
    m9t07q_00a_odBoxOk 5
      ⟨1115, 1131, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_130 :
    m9t07q_00a_odBoxOk 5
      ⟨1131, 1147, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_131 :
    m9t07q_00a_odBoxOk 5
      ⟨1147, 1163, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_132 :
    m9t07q_00a_odBoxOk 5
      ⟨1163, 1179, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_133 :
    m9t07q_00a_odBoxOk 5
      ⟨1179, 1195, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_134 :
    m9t07q_00a_odBoxOk 5
      ⟨1195, 1211, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_135 :
    m9t07q_00a_odBoxOk 5
      ⟨1211, 1227, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_136 :
    m9t07q_00a_odBoxOk 5
      ⟨1227, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_137 :
    m9t07q_00a_odBoxOk 5
      ⟨1243, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_138 :
    m9t07q_00a_odBoxOk 5
      ⟨1259, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_139 :
    m9t07q_00a_odBoxOk 5
      ⟨1275, 1291, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_140 :
    m9t07q_00a_odBoxOk 5
      ⟨1291, 1307, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_141 :
    m9t07q_00a_odBoxOk 5
      ⟨1307, 1323, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_142 :
    m9t07q_00a_odBoxOk 5
      ⟨1323, 1339, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_143 :
    m9t07q_00a_odBoxOk 5
      ⟨1339, 1371, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_144 :
    m9t07q_00a_odBoxOk 5
      ⟨1371, 1403, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_145 :
    m9t07q_00a_odBoxOk 5
      ⟨1403, 1435, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_146 :
    m9t07q_00a_odBoxOk 5
      ⟨1435, 1467, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_147 :
    m9t07q_00a_odBoxOk 5
      ⟨1467, 1499, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_148 :
    m9t07q_00a_odBoxOk 5
      ⟨1499, 1531, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_149 :
    m9t07q_00a_odBoxOk 5
      ⟨1531, 1563, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_150 :
    m9t07q_00a_odBoxOk 5
      ⟨1563, 1595, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_151 :
    m9t07q_00a_odBoxOk 5
      ⟨1595, 1627, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_152 :
    m9t07q_00a_odBoxOk 5
      ⟨1627, 1659, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_153 :
    m9t07q_00a_odBoxOk 5
      ⟨1659, 1691, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_154 :
    m9t07q_00a_odBoxOk 5
      ⟨1691, 1723, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_155 :
    m9t07q_00a_odBoxOk 5
      ⟨1723, 1755, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_156 :
    m9t07q_00a_odBoxOk 5
      ⟨1755, 1787, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_157 :
    m9t07q_00a_odBoxOk 5
      ⟨1787, 1819, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_158 :
    m9t07q_00a_odBoxOk 5
      ⟨1819, 1883, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_159 :
    m9t07q_00a_odBoxOk 5
      ⟨1883, 1947, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_160 :
    m9t07q_00a_odBoxOk 5
      ⟨1947, 2011, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_161 :
    m9t07q_00a_odBoxOk 5
      ⟨2011, 2075, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_162 :
    m9t07q_00a_odBoxOk 5
      ⟨2075, 2139, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_163 :
    m9t07q_00a_odBoxOk 5
      ⟨2139, 2203, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_164 :
    m9t07q_00a_odBoxOk 5
      ⟨2203, 2267, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_165 :
    m9t07q_00a_odBoxOk 5
      ⟨2267, 2331, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_166 :
    m9t07q_00a_odBoxOk 5
      ⟨2331, 2395, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_167 :
    m9t07q_00a_odBoxOk 5
      ⟨2395, 2459, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_168 :
    m9t07q_00a_odBoxOk 5
      ⟨2459, 2523, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_169 :
    m9t07q_00a_odBoxOk 5
      ⟨2523, 2587, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_170 :
    m9t07q_00a_odBoxOk 5
      ⟨2587, 2651, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_171 :
    m9t07q_00a_odBoxOk 5
      ⟨2651, 2715, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_172 :
    m9t07q_00a_odBoxOk 5
      ⟨2715, 2779, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_173 :
    m9t07q_00a_odBoxOk 5
      ⟨2779, 2907, 128, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_174 :
    m9t07q_00a_odBoxOk 5
      ⟨2907, 3035, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_175 :
    m9t07q_00a_odBoxOk 5
      ⟨3035, 3163, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_176 :
    m9t07q_00a_odBoxOk 5
      ⟨3163, 3291, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_177 :
    m9t07q_00a_odBoxOk 5
      ⟨3291, 3419, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_178 :
    m9t07q_00a_odBoxOk 5
      ⟨3419, 3547, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_179 :
    m9t07q_00a_odBoxOk 5
      ⟨3547, 3675, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_180 :
    m9t07q_00a_odBoxOk 5
      ⟨3675, 3803, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_181 :
    m9t07q_00a_odBoxOk 5
      ⟨3803, 3931, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_182 :
    m9t07q_00a_odBoxOk 5
      ⟨3931, 4059, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_183 :
    m9t07q_00a_odBoxOk 5
      ⟨4059, 4187, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_184 :
    m9t07q_00a_odBoxOk 5
      ⟨4187, 4315, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_185 :
    m9t07q_00a_odBoxOk 5
      ⟨4315, 4443, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_186 :
    m9t07q_00a_odBoxOk 5
      ⟨4443, 4571, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_187 :
    m9t07q_00a_odBoxOk 5
      ⟨4571, 4699, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_188 :
    m9t07q_00a_odBoxOk 5
      ⟨4699, 4955, 128, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_189 :
    m9t07q_00a_odBoxOk 5
      ⟨4955, 5211, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_190 :
    m9t07q_00a_odBoxOk 5
      ⟨5211, 5467, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_191 :
    m9t07q_00a_odBoxOk 5
      ⟨5467, 5723, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_192 :
    m9t07q_00a_odBoxOk 5
      ⟨11446, 11867, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_193 :
    m9t07q_00a_odBoxOk 5
      ⟨11867, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_pPos m9t07q_00a_pNeg m9t07q_00a_pPosCol m9t07q_00a_pNegCol
      1030 1031 2795 2796 2000 5
      48 1
      884 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_pPos m9t07q_00a_pNeg m9t07q_00a_pPosCol m9t07q_00a_pNegCol
      1030 1031 2795 2796 2000 5
      48 1
      6 1 (m9t07q_00a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_59 <|
  hr
private theorem m9t07q_00a_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_pPos m9t07q_00a_pNeg m9t07q_00a_pPosCol m9t07q_00a_pNegCol
      1030 1031 2795 2796 2000 5
      48 1
      1035 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_pPos m9t07q_00a_pNeg m9t07q_00a_pPosCol m9t07q_00a_pNegCol
      1030 1031 2795 2796 2000 5
      48 1
      884 128 (m9t07q_00a_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_119 <|
  hr
private theorem m9t07q_00a_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_pPos m9t07q_00a_pNeg m9t07q_00a_pPosCol m9t07q_00a_pNegCol
      1030 1031 2795 2796 2000 5
      48 1
      3675 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_pPos m9t07q_00a_pNeg m9t07q_00a_pPosCol m9t07q_00a_pNegCol
      1030 1031 2795 2796 2000 5
      48 1
      1035 128 (m9t07q_00a_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_179 <|
  hr
private theorem m9t07q_00a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_pPos m9t07q_00a_pNeg m9t07q_00a_pPosCol m9t07q_00a_pNegCol
      1030 1031 2795 2796 2000 5
      48 1
      3675 128 m9t07q_00a_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_od5_193 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_00a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_pPos m9t07q_00a_pNeg m9t07q_00a_pPosCol m9t07q_00a_pNegCol
      1030 1031 2795 2796 2000 5
      48 1
      6 1 m9t07q_00a_od5_boxes = true :=
  m9t07q_00a_od5_ok_s0 <|
  m9t07q_00a_od5_ok_s1 <|
  m9t07q_00a_od5_ok_s2 <|
  m9t07q_00a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
