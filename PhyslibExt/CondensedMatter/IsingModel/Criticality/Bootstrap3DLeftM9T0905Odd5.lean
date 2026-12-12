/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0905Core

/-!
# Mixed Odd Chunk 5 for `[0.516,0.517]x[1.4005,1.401]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t09_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_05_od5_0 :
    m9t09_05_odBoxOk 5
      ⟨96, 97, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_1 :
    m9t09_05_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_2 :
    m9t09_05_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_3 :
    m9t09_05_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_4 :
    m9t09_05_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_5 :
    m9t09_05_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_6 :
    m9t09_05_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_7 :
    m9t09_05_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_8 :
    m9t09_05_odBoxOk 5
      ⟨202, 203, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_9 :
    m9t09_05_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_10 :
    m9t09_05_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_11 :
    m9t09_05_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_12 :
    m9t09_05_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_13 :
    m9t09_05_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_14 :
    m9t09_05_odBoxOk 5
      ⟨411, 412, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_15 :
    m9t09_05_odBoxOk 5
      ⟨412, 413, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_16 :
    m9t09_05_odBoxOk 5
      ⟨413, 414, 64, 42, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_17 :
    m9t09_05_odBoxOk 5
      ⟨828, 829, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_18 :
    m9t09_05_odBoxOk 5
      ⟨829, 830, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_19 :
    m9t09_05_odBoxOk 5
      ⟨830, 831, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_20 :
    m9t09_05_odBoxOk 5
      ⟨831, 832, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_21 :
    m9t09_05_odBoxOk 5
      ⟨1664, 1665, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_22 :
    m9t09_05_odBoxOk 5
      ⟨1665, 1666, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_23 :
    m9t09_05_odBoxOk 5
      ⟨1666, 1667, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_24 :
    m9t09_05_odBoxOk 5
      ⟨1667, 1668, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_25 :
    m9t09_05_odBoxOk 5
      ⟨1668, 1669, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_26 :
    m9t09_05_odBoxOk 5
      ⟨1669, 1670, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_27 :
    m9t09_05_odBoxOk 5
      ⟨1670, 1671, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_28 :
    m9t09_05_odBoxOk 5
      ⟨1671, 1672, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_29 :
    m9t09_05_odBoxOk 5
      ⟨1672, 1673, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_30 :
    m9t09_05_odBoxOk 5
      ⟨1673, 1674, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_31 :
    m9t09_05_odBoxOk 5
      ⟨1674, 1675, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_32 :
    m9t09_05_odBoxOk 5
      ⟨1675, 1676, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_33 :
    m9t09_05_odBoxOk 5
      ⟨1676, 1677, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_34 :
    m9t09_05_odBoxOk 5
      ⟨1677, 1678, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_35 :
    m9t09_05_odBoxOk 5
      ⟨1678, 1679, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_36 :
    m9t09_05_odBoxOk 5
      ⟨1679, 1680, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_37 :
    m9t09_05_odBoxOk 5
      ⟨1680, 1681, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_38 :
    m9t09_05_odBoxOk 5
      ⟨1681, 1682, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_39 :
    m9t09_05_odBoxOk 5
      ⟨1682, 1683, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_40 :
    m9t09_05_odBoxOk 5
      ⟨1683, 1684, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_41 :
    m9t09_05_odBoxOk 5
      ⟨1684, 1685, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_42 :
    m9t09_05_odBoxOk 5
      ⟨1685, 1686, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_43 :
    m9t09_05_odBoxOk 5
      ⟨1686, 1687, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_44 :
    m9t09_05_odBoxOk 5
      ⟨1687, 1688, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_45 :
    m9t09_05_odBoxOk 5
      ⟨844, 845, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_46 :
    m9t09_05_odBoxOk 5
      ⟨845, 846, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_47 :
    m9t09_05_odBoxOk 5
      ⟨846, 847, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_48 :
    m9t09_05_odBoxOk 5
      ⟨847, 848, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_49 :
    m9t09_05_odBoxOk 5
      ⟨848, 849, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_50 :
    m9t09_05_odBoxOk 5
      ⟨849, 850, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_51 :
    m9t09_05_odBoxOk 5
      ⟨850, 851, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_52 :
    m9t09_05_odBoxOk 5
      ⟨851, 852, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_53 :
    m9t09_05_odBoxOk 5
      ⟨852, 853, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_54 :
    m9t09_05_odBoxOk 5
      ⟨853, 854, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_55 :
    m9t09_05_odBoxOk 5
      ⟨854, 855, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_56 :
    m9t09_05_odBoxOk 5
      ⟨855, 856, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_57 :
    m9t09_05_odBoxOk 5
      ⟨856, 857, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_58 :
    m9t09_05_odBoxOk 5
      ⟨857, 858, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_59 :
    m9t09_05_odBoxOk 5
      ⟨858, 859, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_60 :
    m9t09_05_odBoxOk 5
      ⟨859, 860, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_61 :
    m9t09_05_odBoxOk 5
      ⟨860, 861, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_62 :
    m9t09_05_odBoxOk 5
      ⟨861, 862, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_63 :
    m9t09_05_odBoxOk 5
      ⟨862, 863, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_64 :
    m9t09_05_odBoxOk 5
      ⟨863, 864, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_65 :
    m9t09_05_odBoxOk 5
      ⟨864, 865, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_66 :
    m9t09_05_odBoxOk 5
      ⟨865, 866, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_67 :
    m9t09_05_odBoxOk 5
      ⟨866, 867, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_68 :
    m9t09_05_odBoxOk 5
      ⟨867, 868, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_69 :
    m9t09_05_odBoxOk 5
      ⟨868, 869, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_70 :
    m9t09_05_odBoxOk 5
      ⟨869, 870, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_71 :
    m9t09_05_odBoxOk 5
      ⟨870, 871, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_72 :
    m9t09_05_odBoxOk 5
      ⟨871, 872, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_73 :
    m9t09_05_odBoxOk 5
      ⟨872, 873, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_74 :
    m9t09_05_odBoxOk 5
      ⟨873, 874, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_75 :
    m9t09_05_odBoxOk 5
      ⟨874, 875, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_76 :
    m9t09_05_odBoxOk 5
      ⟨875, 876, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_77 :
    m9t09_05_odBoxOk 5
      ⟨876, 877, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_78 :
    m9t09_05_odBoxOk 5
      ⟨877, 878, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_79 :
    m9t09_05_odBoxOk 5
      ⟨878, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_80 :
    m9t09_05_odBoxOk 5
      ⟨879, 880, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_81 :
    m9t09_05_odBoxOk 5
      ⟨880, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_82 :
    m9t09_05_odBoxOk 5
      ⟨881, 882, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_83 :
    m9t09_05_odBoxOk 5
      ⟨882, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_84 :
    m9t09_05_odBoxOk 5
      ⟨883, 884, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_85 :
    m9t09_05_odBoxOk 5
      ⟨884, 885, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_86 :
    m9t09_05_odBoxOk 5
      ⟨885, 886, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_87 :
    m9t09_05_odBoxOk 5
      ⟨886, 887, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_88 :
    m9t09_05_odBoxOk 5
      ⟨887, 888, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_89 :
    m9t09_05_odBoxOk 5
      ⟨888, 889, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_90 :
    m9t09_05_odBoxOk 5
      ⟨889, 890, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_91 :
    m9t09_05_odBoxOk 5
      ⟨890, 891, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_92 :
    m9t09_05_odBoxOk 5
      ⟨891, 892, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_93 :
    m9t09_05_odBoxOk 5
      ⟨892, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_94 :
    m9t09_05_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_95 :
    m9t09_05_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_96 :
    m9t09_05_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_97 :
    m9t09_05_odBoxOk 5
      ⟨896, 897, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_98 :
    m9t09_05_odBoxOk 5
      ⟨897, 898, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_99 :
    m9t09_05_odBoxOk 5
      ⟨898, 899, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_100 :
    m9t09_05_odBoxOk 5
      ⟨899, 901, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_101 :
    m9t09_05_odBoxOk 5
      ⟨901, 903, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_102 :
    m9t09_05_odBoxOk 5
      ⟨903, 905, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_103 :
    m9t09_05_odBoxOk 5
      ⟨905, 907, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_104 :
    m9t09_05_odBoxOk 5
      ⟨907, 909, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_105 :
    m9t09_05_odBoxOk 5
      ⟨909, 911, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_106 :
    m9t09_05_odBoxOk 5
      ⟨911, 913, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_107 :
    m9t09_05_odBoxOk 5
      ⟨913, 915, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_108 :
    m9t09_05_odBoxOk 5
      ⟨915, 917, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_109 :
    m9t09_05_odBoxOk 5
      ⟨917, 919, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_110 :
    m9t09_05_odBoxOk 5
      ⟨919, 921, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_111 :
    m9t09_05_odBoxOk 5
      ⟨921, 923, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_112 :
    m9t09_05_odBoxOk 5
      ⟨923, 925, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_113 :
    m9t09_05_odBoxOk 5
      ⟨925, 927, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_114 :
    m9t09_05_odBoxOk 5
      ⟨927, 929, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_115 :
    m9t09_05_odBoxOk 5
      ⟨929, 931, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_116 :
    m9t09_05_odBoxOk 5
      ⟨931, 933, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_117 :
    m9t09_05_odBoxOk 5
      ⟨933, 937, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_118 :
    m9t09_05_odBoxOk 5
      ⟨937, 941, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_119 :
    m9t09_05_odBoxOk 5
      ⟨941, 945, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_120 :
    m9t09_05_odBoxOk 5
      ⟨945, 949, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_121 :
    m9t09_05_odBoxOk 5
      ⟨949, 953, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_122 :
    m9t09_05_odBoxOk 5
      ⟨953, 957, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_123 :
    m9t09_05_odBoxOk 5
      ⟨957, 961, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_124 :
    m9t09_05_odBoxOk 5
      ⟨961, 965, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_125 :
    m9t09_05_odBoxOk 5
      ⟨965, 969, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_126 :
    m9t09_05_odBoxOk 5
      ⟨969, 973, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_127 :
    m9t09_05_odBoxOk 5
      ⟨973, 977, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_128 :
    m9t09_05_odBoxOk 5
      ⟨977, 981, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_129 :
    m9t09_05_odBoxOk 5
      ⟨981, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_130 :
    m9t09_05_odBoxOk 5
      ⟨989, 997, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_131 :
    m9t09_05_odBoxOk 5
      ⟨997, 1005, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_132 :
    m9t09_05_odBoxOk 5
      ⟨1005, 1013, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_133 :
    m9t09_05_odBoxOk 5
      ⟨1013, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_134 :
    m9t09_05_odBoxOk 5
      ⟨1021, 1029, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_135 :
    m9t09_05_odBoxOk 5
      ⟨1029, 1037, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_136 :
    m9t09_05_odBoxOk 5
      ⟨1037, 1045, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_137 :
    m9t09_05_odBoxOk 5
      ⟨1045, 1053, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_138 :
    m9t09_05_odBoxOk 5
      ⟨1053, 1061, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_139 :
    m9t09_05_odBoxOk 5
      ⟨1061, 1069, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_140 :
    m9t09_05_odBoxOk 5
      ⟨1069, 1077, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_141 :
    m9t09_05_odBoxOk 5
      ⟨1077, 1085, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_142 :
    m9t09_05_odBoxOk 5
      ⟨1085, 1101, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_143 :
    m9t09_05_odBoxOk 5
      ⟨1101, 1117, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_144 :
    m9t09_05_odBoxOk 5
      ⟨1117, 1133, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_145 :
    m9t09_05_odBoxOk 5
      ⟨1133, 1149, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_146 :
    m9t09_05_odBoxOk 5
      ⟨1149, 1165, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_147 :
    m9t09_05_odBoxOk 5
      ⟨1165, 1181, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_148 :
    m9t09_05_odBoxOk 5
      ⟨1181, 1197, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_149 :
    m9t09_05_odBoxOk 5
      ⟨1197, 1213, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_150 :
    m9t09_05_odBoxOk 5
      ⟨1213, 1229, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_151 :
    m9t09_05_odBoxOk 5
      ⟨1229, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_152 :
    m9t09_05_odBoxOk 5
      ⟨1245, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_153 :
    m9t09_05_odBoxOk 5
      ⟨1261, 1277, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_154 :
    m9t09_05_odBoxOk 5
      ⟨1277, 1293, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_155 :
    m9t09_05_odBoxOk 5
      ⟨1293, 1309, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_156 :
    m9t09_05_odBoxOk 5
      ⟨1309, 1325, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_157 :
    m9t09_05_odBoxOk 5
      ⟨1325, 1341, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_158 :
    m9t09_05_odBoxOk 5
      ⟨1341, 1357, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_159 :
    m9t09_05_odBoxOk 5
      ⟨1357, 1389, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_160 :
    m9t09_05_odBoxOk 5
      ⟨1389, 1421, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_161 :
    m9t09_05_odBoxOk 5
      ⟨1421, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_162 :
    m9t09_05_odBoxOk 5
      ⟨1453, 1485, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_163 :
    m9t09_05_odBoxOk 5
      ⟨1485, 1517, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_164 :
    m9t09_05_odBoxOk 5
      ⟨1517, 1549, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_165 :
    m9t09_05_odBoxOk 5
      ⟨1549, 1581, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_166 :
    m9t09_05_odBoxOk 5
      ⟨1581, 1613, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_167 :
    m9t09_05_odBoxOk 5
      ⟨1613, 1645, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_168 :
    m9t09_05_odBoxOk 5
      ⟨1645, 1677, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_169 :
    m9t09_05_odBoxOk 5
      ⟨1677, 1709, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_170 :
    m9t09_05_odBoxOk 5
      ⟨1709, 1741, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_171 :
    m9t09_05_odBoxOk 5
      ⟨1741, 1773, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_172 :
    m9t09_05_odBoxOk 5
      ⟨1773, 1805, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_173 :
    m9t09_05_odBoxOk 5
      ⟨1805, 1837, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_174 :
    m9t09_05_odBoxOk 5
      ⟨1837, 1869, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_175 :
    m9t09_05_odBoxOk 5
      ⟨1869, 1901, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_176 :
    m9t09_05_odBoxOk 5
      ⟨1901, 1933, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_177 :
    m9t09_05_odBoxOk 5
      ⟨1933, 1965, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_178 :
    m9t09_05_odBoxOk 5
      ⟨1965, 2029, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_179 :
    m9t09_05_odBoxOk 5
      ⟨2029, 2093, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_180 :
    m9t09_05_odBoxOk 5
      ⟨2093, 2157, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_181 :
    m9t09_05_odBoxOk 5
      ⟨2157, 2221, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_182 :
    m9t09_05_odBoxOk 5
      ⟨2221, 2285, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_183 :
    m9t09_05_odBoxOk 5
      ⟨2285, 2349, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_184 :
    m9t09_05_odBoxOk 5
      ⟨2349, 2413, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_185 :
    m9t09_05_odBoxOk 5
      ⟨2413, 2477, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_186 :
    m9t09_05_odBoxOk 5
      ⟨2477, 2541, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_187 :
    m9t09_05_odBoxOk 5
      ⟨2541, 2605, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_188 :
    m9t09_05_odBoxOk 5
      ⟨2605, 2669, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_189 :
    m9t09_05_odBoxOk 5
      ⟨2669, 2733, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_190 :
    m9t09_05_odBoxOk 5
      ⟨2733, 2797, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_191 :
    m9t09_05_odBoxOk 5
      ⟨2797, 2861, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_192 :
    m9t09_05_odBoxOk 5
      ⟨2861, 2989, 128, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_193 :
    m9t09_05_odBoxOk 5
      ⟨2989, 3117, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_194 :
    m9t09_05_odBoxOk 5
      ⟨3117, 3245, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_195 :
    m9t09_05_odBoxOk 5
      ⟨3245, 3373, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_196 :
    m9t09_05_odBoxOk 5
      ⟨3373, 3501, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_197 :
    m9t09_05_odBoxOk 5
      ⟨3501, 3629, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_198 :
    m9t09_05_odBoxOk 5
      ⟨3629, 3757, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_199 :
    m9t09_05_odBoxOk 5
      ⟨3757, 3885, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_200 :
    m9t09_05_odBoxOk 5
      ⟨3885, 4013, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_201 :
    m9t09_05_odBoxOk 5
      ⟨4013, 4141, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_202 :
    m9t09_05_odBoxOk 5
      ⟨4141, 4269, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_203 :
    m9t09_05_odBoxOk 5
      ⟨4269, 4397, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_204 :
    m9t09_05_odBoxOk 5
      ⟨4397, 4525, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_205 :
    m9t09_05_odBoxOk 5
      ⟨4525, 4653, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_206 :
    m9t09_05_odBoxOk 5
      ⟨4653, 4909, 128, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_207 :
    m9t09_05_odBoxOk 5
      ⟨4909, 5165, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_208 :
    m9t09_05_odBoxOk 5
      ⟨5165, 5421, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_209 :
    m9t09_05_odBoxOk 5
      ⟨5421, 5677, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_210 :
    m9t09_05_odBoxOk 5
      ⟨11354, 11821, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_211 :
    m9t09_05_odBoxOk 5
      ⟨11821, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_05_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_05_pPos m9t09_05_pNeg m9t09_05_pPosCol m9t09_05_pNegCol
      1032 1034 2801 2802 2000 5
      48 1
      859 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_05_pPos m9t09_05_pNeg m9t09_05_pPosCol m9t09_05_pNegCol
      1032 1034 2801 2802 2000 5
      48 1
      6 1 (m9t09_05_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_59 <|
  hr
private theorem m9t09_05_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_05_pPos m9t09_05_pNeg m9t09_05_pPosCol m9t09_05_pNegCol
      1032 1034 2801 2802 2000 5
      48 1
      945 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_05_pPos m9t09_05_pNeg m9t09_05_pPosCol m9t09_05_pNegCol
      1032 1034 2801 2802 2000 5
      48 1
      859 128 (m9t09_05_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_119 <|
  hr
private theorem m9t09_05_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_05_pPos m9t09_05_pNeg m9t09_05_pPosCol m9t09_05_pNegCol
      1032 1034 2801 2802 2000 5
      48 1
      2093 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_05_pPos m9t09_05_pNeg m9t09_05_pPosCol m9t09_05_pNegCol
      1032 1034 2801 2802 2000 5
      48 1
      945 128 (m9t09_05_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_179 <|
  hr
private theorem m9t09_05_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_05_pPos m9t09_05_pNeg m9t09_05_pPosCol m9t09_05_pNegCol
      1032 1034 2801 2802 2000 5
      48 1
      2093 128 m9t09_05_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_05_od5_211 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_05_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_05_pPos m9t09_05_pNeg m9t09_05_pPosCol m9t09_05_pNegCol
      1032 1034 2801 2802 2000 5
      48 1
      6 1 m9t09_05_od5_boxes = true :=
  m9t09_05_od5_ok_s0 <|
  m9t09_05_od5_ok_s1 <|
  m9t09_05_od5_ok_s2 <|
  m9t09_05_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
