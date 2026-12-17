/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102baCore

/-!
# Mixed Odd Chunk 5 for `[0.51805,0.518225]x[1.3965,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r1_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02ba_od5_0 :
    b6r1_02ba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_1 :
    b6r1_02ba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_2 :
    b6r1_02ba_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_3 :
    b6r1_02ba_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_4 :
    b6r1_02ba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_5 :
    b6r1_02ba_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_6 :
    b6r1_02ba_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_7 :
    b6r1_02ba_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_8 :
    b6r1_02ba_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_9 :
    b6r1_02ba_odBoxOk 5
      ⟨204, 205, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_10 :
    b6r1_02ba_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_11 :
    b6r1_02ba_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_12 :
    b6r1_02ba_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_13 :
    b6r1_02ba_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_14 :
    b6r1_02ba_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_15 :
    b6r1_02ba_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_16 :
    b6r1_02ba_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_17 :
    b6r1_02ba_odBoxOk 5
      ⟨833, 834, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_18 :
    b6r1_02ba_odBoxOk 5
      ⟨834, 835, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_19 :
    b6r1_02ba_odBoxOk 5
      ⟨835, 836, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_20 :
    b6r1_02ba_odBoxOk 5
      ⟨836, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_21 :
    b6r1_02ba_odBoxOk 5
      ⟨837, 838, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_22 :
    b6r1_02ba_odBoxOk 5
      ⟨838, 839, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_23 :
    b6r1_02ba_odBoxOk 5
      ⟨839, 840, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_24 :
    b6r1_02ba_odBoxOk 5
      ⟨840, 841, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_25 :
    b6r1_02ba_odBoxOk 5
      ⟨841, 842, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_26 :
    b6r1_02ba_odBoxOk 5
      ⟨842, 843, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_27 :
    b6r1_02ba_odBoxOk 5
      ⟨1686, 1687, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_28 :
    b6r1_02ba_odBoxOk 5
      ⟨1687, 1688, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_29 :
    b6r1_02ba_odBoxOk 5
      ⟨1688, 1689, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_30 :
    b6r1_02ba_odBoxOk 5
      ⟨1689, 1690, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_31 :
    b6r1_02ba_odBoxOk 5
      ⟨1690, 1691, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_32 :
    b6r1_02ba_odBoxOk 5
      ⟨1691, 1692, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_33 :
    b6r1_02ba_odBoxOk 5
      ⟨1692, 1693, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_34 :
    b6r1_02ba_odBoxOk 5
      ⟨1693, 1694, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_35 :
    b6r1_02ba_odBoxOk 5
      ⟨1694, 1695, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_36 :
    b6r1_02ba_odBoxOk 5
      ⟨1695, 1696, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_37 :
    b6r1_02ba_odBoxOk 5
      ⟨1696, 1697, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_38 :
    b6r1_02ba_odBoxOk 5
      ⟨1697, 1698, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_39 :
    b6r1_02ba_odBoxOk 5
      ⟨1698, 1699, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_40 :
    b6r1_02ba_odBoxOk 5
      ⟨1699, 1700, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_41 :
    b6r1_02ba_odBoxOk 5
      ⟨1700, 1701, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_42 :
    b6r1_02ba_odBoxOk 5
      ⟨1701, 1702, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_43 :
    b6r1_02ba_odBoxOk 5
      ⟨851, 852, 128, 42, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_44 :
    b6r1_02ba_odBoxOk 5
      ⟨852, 853, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_45 :
    b6r1_02ba_odBoxOk 5
      ⟨853, 854, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_46 :
    b6r1_02ba_odBoxOk 5
      ⟨854, 855, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_47 :
    b6r1_02ba_odBoxOk 5
      ⟨855, 856, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_48 :
    b6r1_02ba_odBoxOk 5
      ⟨856, 857, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_49 :
    b6r1_02ba_odBoxOk 5
      ⟨857, 858, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_50 :
    b6r1_02ba_odBoxOk 5
      ⟨858, 859, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_51 :
    b6r1_02ba_odBoxOk 5
      ⟨859, 860, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_52 :
    b6r1_02ba_odBoxOk 5
      ⟨860, 861, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_53 :
    b6r1_02ba_odBoxOk 5
      ⟨861, 862, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_54 :
    b6r1_02ba_odBoxOk 5
      ⟨862, 863, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_55 :
    b6r1_02ba_odBoxOk 5
      ⟨863, 864, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_56 :
    b6r1_02ba_odBoxOk 5
      ⟨864, 865, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_57 :
    b6r1_02ba_odBoxOk 5
      ⟨865, 866, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_58 :
    b6r1_02ba_odBoxOk 5
      ⟨866, 867, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_59 :
    b6r1_02ba_odBoxOk 5
      ⟨867, 868, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_60 :
    b6r1_02ba_odBoxOk 5
      ⟨868, 869, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_61 :
    b6r1_02ba_odBoxOk 5
      ⟨869, 870, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_62 :
    b6r1_02ba_odBoxOk 5
      ⟨870, 871, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_63 :
    b6r1_02ba_odBoxOk 5
      ⟨871, 872, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_64 :
    b6r1_02ba_odBoxOk 5
      ⟨872, 873, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_65 :
    b6r1_02ba_odBoxOk 5
      ⟨873, 874, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_66 :
    b6r1_02ba_odBoxOk 5
      ⟨874, 875, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_67 :
    b6r1_02ba_odBoxOk 5
      ⟨875, 876, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_68 :
    b6r1_02ba_odBoxOk 5
      ⟨876, 877, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_69 :
    b6r1_02ba_odBoxOk 5
      ⟨877, 878, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_70 :
    b6r1_02ba_odBoxOk 5
      ⟨878, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_71 :
    b6r1_02ba_odBoxOk 5
      ⟨879, 880, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_72 :
    b6r1_02ba_odBoxOk 5
      ⟨880, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_73 :
    b6r1_02ba_odBoxOk 5
      ⟨881, 882, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_74 :
    b6r1_02ba_odBoxOk 5
      ⟨882, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_75 :
    b6r1_02ba_odBoxOk 5
      ⟨883, 884, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_76 :
    b6r1_02ba_odBoxOk 5
      ⟨884, 885, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_77 :
    b6r1_02ba_odBoxOk 5
      ⟨885, 886, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_78 :
    b6r1_02ba_odBoxOk 5
      ⟨886, 887, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_79 :
    b6r1_02ba_odBoxOk 5
      ⟨887, 888, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_80 :
    b6r1_02ba_odBoxOk 5
      ⟨888, 889, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_81 :
    b6r1_02ba_odBoxOk 5
      ⟨889, 890, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_82 :
    b6r1_02ba_odBoxOk 5
      ⟨890, 891, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_83 :
    b6r1_02ba_odBoxOk 5
      ⟨891, 892, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_84 :
    b6r1_02ba_odBoxOk 5
      ⟨892, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_85 :
    b6r1_02ba_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_86 :
    b6r1_02ba_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_87 :
    b6r1_02ba_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_88 :
    b6r1_02ba_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_89 :
    b6r1_02ba_odBoxOk 5
      ⟨897, 898, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_90 :
    b6r1_02ba_odBoxOk 5
      ⟨898, 899, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_91 :
    b6r1_02ba_odBoxOk 5
      ⟨899, 900, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_92 :
    b6r1_02ba_odBoxOk 5
      ⟨900, 901, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_93 :
    b6r1_02ba_odBoxOk 5
      ⟨901, 902, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_94 :
    b6r1_02ba_odBoxOk 5
      ⟨902, 903, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_95 :
    b6r1_02ba_odBoxOk 5
      ⟨903, 904, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_96 :
    b6r1_02ba_odBoxOk 5
      ⟨904, 905, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_97 :
    b6r1_02ba_odBoxOk 5
      ⟨905, 906, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_98 :
    b6r1_02ba_odBoxOk 5
      ⟨906, 907, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_99 :
    b6r1_02ba_odBoxOk 5
      ⟨907, 908, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_100 :
    b6r1_02ba_odBoxOk 5
      ⟨908, 909, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_101 :
    b6r1_02ba_odBoxOk 5
      ⟨909, 910, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_102 :
    b6r1_02ba_odBoxOk 5
      ⟨910, 911, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_103 :
    b6r1_02ba_odBoxOk 5
      ⟨911, 912, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_104 :
    b6r1_02ba_odBoxOk 5
      ⟨912, 913, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_105 :
    b6r1_02ba_odBoxOk 5
      ⟨913, 914, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_106 :
    b6r1_02ba_odBoxOk 5
      ⟨914, 915, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_107 :
    b6r1_02ba_odBoxOk 5
      ⟨915, 916, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_108 :
    b6r1_02ba_odBoxOk 5
      ⟨916, 917, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_109 :
    b6r1_02ba_odBoxOk 5
      ⟨917, 918, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_110 :
    b6r1_02ba_odBoxOk 5
      ⟨918, 919, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_111 :
    b6r1_02ba_odBoxOk 5
      ⟨919, 920, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_112 :
    b6r1_02ba_odBoxOk 5
      ⟨920, 921, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_113 :
    b6r1_02ba_odBoxOk 5
      ⟨921, 922, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_114 :
    b6r1_02ba_odBoxOk 5
      ⟨922, 923, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_115 :
    b6r1_02ba_odBoxOk 5
      ⟨923, 924, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_116 :
    b6r1_02ba_odBoxOk 5
      ⟨924, 925, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_117 :
    b6r1_02ba_odBoxOk 5
      ⟨925, 926, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_118 :
    b6r1_02ba_odBoxOk 5
      ⟨926, 927, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_119 :
    b6r1_02ba_odBoxOk 5
      ⟨927, 928, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_120 :
    b6r1_02ba_odBoxOk 5
      ⟨928, 929, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_121 :
    b6r1_02ba_odBoxOk 5
      ⟨929, 931, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_122 :
    b6r1_02ba_odBoxOk 5
      ⟨931, 933, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_123 :
    b6r1_02ba_odBoxOk 5
      ⟨933, 935, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_124 :
    b6r1_02ba_odBoxOk 5
      ⟨935, 937, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_125 :
    b6r1_02ba_odBoxOk 5
      ⟨937, 939, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_126 :
    b6r1_02ba_odBoxOk 5
      ⟨939, 941, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_127 :
    b6r1_02ba_odBoxOk 5
      ⟨941, 943, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_128 :
    b6r1_02ba_odBoxOk 5
      ⟨943, 945, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_129 :
    b6r1_02ba_odBoxOk 5
      ⟨945, 947, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_130 :
    b6r1_02ba_odBoxOk 5
      ⟨947, 949, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_131 :
    b6r1_02ba_odBoxOk 5
      ⟨949, 951, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_132 :
    b6r1_02ba_odBoxOk 5
      ⟨951, 953, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_133 :
    b6r1_02ba_odBoxOk 5
      ⟨953, 955, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_134 :
    b6r1_02ba_odBoxOk 5
      ⟨955, 957, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_135 :
    b6r1_02ba_odBoxOk 5
      ⟨957, 961, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_136 :
    b6r1_02ba_odBoxOk 5
      ⟨961, 965, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_137 :
    b6r1_02ba_odBoxOk 5
      ⟨965, 969, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_138 :
    b6r1_02ba_odBoxOk 5
      ⟨969, 973, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_139 :
    b6r1_02ba_odBoxOk 5
      ⟨973, 977, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_140 :
    b6r1_02ba_odBoxOk 5
      ⟨977, 981, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_141 :
    b6r1_02ba_odBoxOk 5
      ⟨981, 985, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_142 :
    b6r1_02ba_odBoxOk 5
      ⟨985, 989, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_143 :
    b6r1_02ba_odBoxOk 5
      ⟨989, 993, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_144 :
    b6r1_02ba_odBoxOk 5
      ⟨993, 997, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_145 :
    b6r1_02ba_odBoxOk 5
      ⟨997, 1001, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_146 :
    b6r1_02ba_odBoxOk 5
      ⟨1001, 1005, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_147 :
    b6r1_02ba_odBoxOk 5
      ⟨1005, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_148 :
    b6r1_02ba_odBoxOk 5
      ⟨1009, 1013, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_149 :
    b6r1_02ba_odBoxOk 5
      ⟨1013, 1021, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_150 :
    b6r1_02ba_odBoxOk 5
      ⟨1021, 1029, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_151 :
    b6r1_02ba_odBoxOk 5
      ⟨1029, 1037, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_152 :
    b6r1_02ba_odBoxOk 5
      ⟨1037, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_153 :
    b6r1_02ba_odBoxOk 5
      ⟨1045, 1053, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_154 :
    b6r1_02ba_odBoxOk 5
      ⟨1053, 1061, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_155 :
    b6r1_02ba_odBoxOk 5
      ⟨1061, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_156 :
    b6r1_02ba_odBoxOk 5
      ⟨1069, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_157 :
    b6r1_02ba_odBoxOk 5
      ⟨1077, 1085, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_158 :
    b6r1_02ba_odBoxOk 5
      ⟨1085, 1093, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_159 :
    b6r1_02ba_odBoxOk 5
      ⟨1093, 1101, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_160 :
    b6r1_02ba_odBoxOk 5
      ⟨1101, 1109, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_161 :
    b6r1_02ba_odBoxOk 5
      ⟨1109, 1117, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_162 :
    b6r1_02ba_odBoxOk 5
      ⟨1117, 1125, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_163 :
    b6r1_02ba_odBoxOk 5
      ⟨1125, 1133, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_164 :
    b6r1_02ba_odBoxOk 5
      ⟨1133, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_165 :
    b6r1_02ba_odBoxOk 5
      ⟨1141, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_166 :
    b6r1_02ba_odBoxOk 5
      ⟨1149, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_167 :
    b6r1_02ba_odBoxOk 5
      ⟨1157, 1173, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_168 :
    b6r1_02ba_odBoxOk 5
      ⟨1173, 1189, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_169 :
    b6r1_02ba_odBoxOk 5
      ⟨1189, 1205, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_170 :
    b6r1_02ba_odBoxOk 5
      ⟨1205, 1221, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_171 :
    b6r1_02ba_odBoxOk 5
      ⟨1221, 1237, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_172 :
    b6r1_02ba_odBoxOk 5
      ⟨1237, 1253, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_173 :
    b6r1_02ba_odBoxOk 5
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_174 :
    b6r1_02ba_odBoxOk 5
      ⟨1269, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_175 :
    b6r1_02ba_odBoxOk 5
      ⟨1285, 1301, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_176 :
    b6r1_02ba_odBoxOk 5
      ⟨1301, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_177 :
    b6r1_02ba_odBoxOk 5
      ⟨1317, 1333, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_178 :
    b6r1_02ba_odBoxOk 5
      ⟨1333, 1349, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_179 :
    b6r1_02ba_odBoxOk 5
      ⟨1349, 1365, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_180 :
    b6r1_02ba_odBoxOk 5
      ⟨1365, 1381, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_181 :
    b6r1_02ba_odBoxOk 5
      ⟨1381, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_182 :
    b6r1_02ba_odBoxOk 5
      ⟨1397, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_183 :
    b6r1_02ba_odBoxOk 5
      ⟨1413, 1429, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_184 :
    b6r1_02ba_odBoxOk 5
      ⟨1429, 1445, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_185 :
    b6r1_02ba_odBoxOk 5
      ⟨1445, 1461, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_186 :
    b6r1_02ba_odBoxOk 5
      ⟨1461, 1477, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_187 :
    b6r1_02ba_odBoxOk 5
      ⟨1477, 1493, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_188 :
    b6r1_02ba_odBoxOk 5
      ⟨1493, 1509, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_189 :
    b6r1_02ba_odBoxOk 5
      ⟨1509, 1525, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_190 :
    b6r1_02ba_odBoxOk 5
      ⟨1525, 1541, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_191 :
    b6r1_02ba_odBoxOk 5
      ⟨1541, 1557, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_192 :
    b6r1_02ba_odBoxOk 5
      ⟨1557, 1589, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_193 :
    b6r1_02ba_odBoxOk 5
      ⟨1589, 1621, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_194 :
    b6r1_02ba_odBoxOk 5
      ⟨1621, 1653, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_195 :
    b6r1_02ba_odBoxOk 5
      ⟨1653, 1685, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_196 :
    b6r1_02ba_odBoxOk 5
      ⟨1685, 1717, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_197 :
    b6r1_02ba_odBoxOk 5
      ⟨1717, 1749, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_198 :
    b6r1_02ba_odBoxOk 5
      ⟨1749, 1781, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_199 :
    b6r1_02ba_odBoxOk 5
      ⟨1781, 1813, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_200 :
    b6r1_02ba_odBoxOk 5
      ⟨1813, 1845, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_201 :
    b6r1_02ba_odBoxOk 5
      ⟨1845, 1877, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_202 :
    b6r1_02ba_odBoxOk 5
      ⟨1877, 1909, 128, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_203 :
    b6r1_02ba_odBoxOk 5
      ⟨1909, 1941, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_204 :
    b6r1_02ba_odBoxOk 5
      ⟨1941, 1973, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_205 :
    b6r1_02ba_odBoxOk 5
      ⟨1973, 2005, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_206 :
    b6r1_02ba_odBoxOk 5
      ⟨2005, 2037, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_207 :
    b6r1_02ba_odBoxOk 5
      ⟨2037, 2069, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_208 :
    b6r1_02ba_odBoxOk 5
      ⟨2069, 2101, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_209 :
    b6r1_02ba_odBoxOk 5
      ⟨2101, 2133, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_210 :
    b6r1_02ba_odBoxOk 5
      ⟨2133, 2165, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_211 :
    b6r1_02ba_odBoxOk 5
      ⟨2165, 2197, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_212 :
    b6r1_02ba_odBoxOk 5
      ⟨2197, 2229, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_213 :
    b6r1_02ba_odBoxOk 5
      ⟨2229, 2261, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_214 :
    b6r1_02ba_odBoxOk 5
      ⟨2261, 2325, 128, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_215 :
    b6r1_02ba_odBoxOk 5
      ⟨2325, 2389, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_216 :
    b6r1_02ba_odBoxOk 5
      ⟨2389, 2453, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_217 :
    b6r1_02ba_odBoxOk 5
      ⟨2453, 2517, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_218 :
    b6r1_02ba_odBoxOk 5
      ⟨2517, 2581, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_219 :
    b6r1_02ba_odBoxOk 5
      ⟨2581, 2645, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_220 :
    b6r1_02ba_odBoxOk 5
      ⟨2645, 2709, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_221 :
    b6r1_02ba_odBoxOk 5
      ⟨2709, 2773, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_222 :
    b6r1_02ba_odBoxOk 5
      ⟨2773, 2837, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_223 :
    b6r1_02ba_odBoxOk 5
      ⟨2837, 2901, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_224 :
    b6r1_02ba_odBoxOk 5
      ⟨2901, 2965, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_225 :
    b6r1_02ba_odBoxOk 5
      ⟨2965, 3029, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_226 :
    b6r1_02ba_odBoxOk 5
      ⟨3029, 3093, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_227 :
    b6r1_02ba_odBoxOk 5
      ⟨3093, 3157, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_228 :
    b6r1_02ba_odBoxOk 5
      ⟨3157, 3221, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_229 :
    b6r1_02ba_odBoxOk 5
      ⟨3221, 3285, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_230 :
    b6r1_02ba_odBoxOk 5
      ⟨3285, 3349, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_231 :
    b6r1_02ba_odBoxOk 5
      ⟨3349, 3413, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_232 :
    b6r1_02ba_odBoxOk 5
      ⟨3413, 3541, 128, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_233 :
    b6r1_02ba_odBoxOk 5
      ⟨3541, 3669, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_234 :
    b6r1_02ba_odBoxOk 5
      ⟨3669, 3797, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_235 :
    b6r1_02ba_odBoxOk 5
      ⟨3797, 3925, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_236 :
    b6r1_02ba_odBoxOk 5
      ⟨3925, 4053, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_237 :
    b6r1_02ba_odBoxOk 5
      ⟨4053, 4181, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_238 :
    b6r1_02ba_odBoxOk 5
      ⟨4181, 4309, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_239 :
    b6r1_02ba_odBoxOk 5
      ⟨4309, 4437, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_240 :
    b6r1_02ba_odBoxOk 5
      ⟨4437, 4565, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_241 :
    b6r1_02ba_odBoxOk 5
      ⟨4565, 4693, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_242 :
    b6r1_02ba_odBoxOk 5
      ⟨4693, 4821, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_243 :
    b6r1_02ba_odBoxOk 5
      ⟨4821, 4949, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_244 :
    b6r1_02ba_odBoxOk 5
      ⟨4949, 5077, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_245 :
    b6r1_02ba_odBoxOk 5
      ⟨5077, 5205, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_246 :
    b6r1_02ba_odBoxOk 5
      ⟨5205, 5333, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_247 :
    b6r1_02ba_odBoxOk 5
      ⟨5333, 5461, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_248 :
    b6r1_02ba_odBoxOk 5
      ⟨5461, 5589, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_249 :
    b6r1_02ba_odBoxOk 5
      ⟨5589, 5717, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_250 :
    b6r1_02ba_odBoxOk 5
      ⟨5717, 5845, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_251 :
    b6r1_02ba_odBoxOk 5
      ⟨5845, 6101, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_252 :
    b6r1_02ba_odBoxOk 5
      ⟨6101, 6144, 128, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 5
      48 1
      868 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 5
      48 1
      6 1 (b6r1_02ba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_59 <|
  hr
private theorem b6r1_02ba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 5
      48 1
      928 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 5
      48 1
      868 128 (b6r1_02ba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_119 <|
  hr
private theorem b6r1_02ba_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 5
      48 1
      1365 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 5
      48 1
      928 128 (b6r1_02ba_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_179 <|
  hr
private theorem b6r1_02ba_od5_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 5
      48 1
      4437 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 5
      48 1
      1365 128 (b6r1_02ba_od5_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_239 <|
  hr
private theorem b6r1_02ba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 5
      48 1
      4437 128 b6r1_02ba_od5_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_od5_252 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_02ba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_pPos b6r1_02ba_pNeg b6r1_02ba_pPosCol b6r1_02ba_pNegCol
      20722 20729 55860 55880 40000 5
      48 1
      6 1 b6r1_02ba_od5_boxes = true :=
  b6r1_02ba_od5_ok_s0 <|
  b6r1_02ba_od5_ok_s1 <|
  b6r1_02ba_od5_ok_s2 <|
  b6r1_02ba_od5_ok_s3 <|
  b6r1_02ba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
