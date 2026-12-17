/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaCore

/-!
# Mixed Odd Chunk 5 for `[0.518312,0.518356]x[1.3965,1.396625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r1_02bbabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02bbabaa_od5_0 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_1 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_2 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_3 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_4 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_5 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_6 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_7 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_8 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_9 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨204, 205, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_10 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_11 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_12 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_13 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_14 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_15 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_16 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_17 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨833, 834, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_18 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨834, 835, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_19 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨835, 836, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_20 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨836, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_21 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨837, 838, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_22 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨838, 839, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_23 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨839, 840, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_24 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨840, 841, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_25 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1682, 1683, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_26 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1683, 1684, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_27 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1684, 1685, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_28 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1685, 1686, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_29 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1686, 1687, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_30 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1687, 1688, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_31 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1688, 1689, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_32 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1689, 1690, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_33 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1690, 1691, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_34 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1691, 1692, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_35 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1692, 1693, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_36 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1693, 1694, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_37 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1694, 1695, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_38 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1695, 1696, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_39 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1696, 1697, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_40 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1697, 1698, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_41 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1698, 1699, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_42 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1699, 1700, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_43 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1700, 1701, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_44 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1701, 1702, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_45 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1702, 1703, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_46 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1703, 1704, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_47 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1704, 1705, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_48 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1705, 1706, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_49 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1706, 1707, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_50 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1707, 1708, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_51 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1708, 1709, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_52 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1709, 1710, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_53 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨855, 856, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_54 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨856, 857, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_55 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨857, 858, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_56 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨858, 859, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_57 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨859, 860, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_58 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨860, 861, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_59 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨861, 862, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_60 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨862, 863, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_61 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨863, 864, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_62 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨864, 865, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_63 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨865, 866, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_64 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨866, 867, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_65 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨867, 868, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_66 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨868, 869, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_67 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨869, 870, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_68 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨870, 871, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_69 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨871, 872, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_70 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨872, 873, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_71 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨873, 874, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_72 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨874, 875, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_73 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨875, 876, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_74 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨876, 877, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_75 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨877, 878, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_76 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨878, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_77 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨879, 880, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_78 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨880, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_79 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨881, 882, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_80 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨882, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_81 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨883, 884, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_82 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨884, 885, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_83 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨885, 886, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_84 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨886, 887, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_85 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨887, 888, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_86 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨888, 889, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_87 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨889, 890, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_88 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨890, 891, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_89 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨891, 892, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_90 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨892, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_91 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_92 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_93 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨895, 896, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_94 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨896, 897, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_95 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨897, 898, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_96 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨898, 899, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_97 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨899, 900, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_98 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨900, 901, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_99 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨901, 902, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_100 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨902, 903, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_101 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨903, 904, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_102 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨904, 905, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_103 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨905, 906, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_104 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1812, 1813, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_105 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1813, 1814, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_106 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1814, 1815, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_107 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1815, 1816, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_108 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1816, 1817, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_109 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1817, 1818, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_110 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1818, 1819, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_111 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1819, 1820, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_112 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1820, 1821, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_113 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1821, 1822, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_114 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1822, 1823, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_115 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1823, 1824, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_116 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1824, 1825, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_117 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1825, 1826, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_118 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1826, 1827, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_119 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1827, 1828, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_120 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1828, 1829, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_121 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1829, 1830, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_122 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1830, 1831, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_123 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨1831, 1832, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_124 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨916, 917, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_125 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨917, 918, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_126 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨918, 919, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_127 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨919, 920, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_128 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨920, 921, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_129 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨921, 922, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_130 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨922, 923, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_131 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨923, 924, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_132 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨924, 925, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_133 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨925, 926, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_134 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨926, 927, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_135 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨927, 928, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_136 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨928, 929, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_137 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨929, 930, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_138 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨465, 466, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_139 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨466, 467, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_140 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨467, 468, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_141 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨468, 469, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_142 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨469, 470, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_143 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨470, 471, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_144 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨471, 472, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_145 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨472, 473, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_146 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨473, 474, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_147 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨474, 475, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_148 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨475, 476, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_149 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨476, 477, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_150 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨477, 478, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_151 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨239, 240, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_152 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨240, 241, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_153 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_154 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_155 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_156 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_157 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_158 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_159 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_160 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_161 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨249, 250, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_162 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨250, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_163 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_164 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_165 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_166 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨127, 128, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_167 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨128, 129, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_168 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨129, 130, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_169 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨130, 131, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_170 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨131, 132, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_171 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨132, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_172 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨133, 134, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_173 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨134, 135, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_174 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_175 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_176 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_177 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨138, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_178 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨139, 140, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_179 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨140, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_180 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨141, 142, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_181 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨142, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_182 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨143, 144, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_183 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨72, 73, 8, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_184 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨73, 74, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_185 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨74, 75, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_186 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_187 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_188 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨77, 78, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_189 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨78, 79, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_190 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_191 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_192 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_193 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_194 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_195 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_196 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_197 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_198 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨87, 88, 8, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_199 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨88, 89, 8, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_200 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨89, 90, 8, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_201 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨90, 91, 8, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_202 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨91, 92, 8, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_203 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨92, 93, 8, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_204 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨93, 94, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_205 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨94, 95, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_206 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨95, 96, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_207 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨96, 97, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_208 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨97, 98, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_209 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨49, 50, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_210 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨50, 51, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_211 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_212 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨52, 53, 4, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_213 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨53, 54, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_214 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨54, 55, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_215 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨55, 56, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_216 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_217 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_218 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_219 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_220 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_221 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨61, 62, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_222 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨62, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_223 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨63, 64, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_224 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_225 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_226 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_227 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_228 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_229 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨69, 70, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_230 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_231 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨71, 73, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_232 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_233 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_234 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_235 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_236 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_237 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_238 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_239 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_240 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_241 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_242 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_243 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_244 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_245 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_246 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨101, 103, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_247 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨103, 105, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_248 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨105, 107, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_249 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_250 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_251 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_252 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_253 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_254 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_255 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_256 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_257 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_258 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_259 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_260 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_261 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_262 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_263 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_264 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_265 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_266 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_267 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_268 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_269 :
    b6r1_02bbabaa_odBoxOk 5
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 5
      48 1
      862 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 5
      48 1
      6 1 (b6r1_02bbabaa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_59 <|
  hr
private theorem b6r1_02bbabaa_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 5
      48 1
      1828 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 5
      48 1
      862 128 (b6r1_02bbabaa_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_119 <|
  hr
private theorem b6r1_02bbabaa_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 5
      48 1
      141 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 5
      48 1
      1828 256 (b6r1_02bbabaa_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_179 <|
  hr
private theorem b6r1_02bbabaa_od5_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 5
      48 1
      89 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 5
      48 1
      141 16 (b6r1_02bbabaa_od5_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_239 <|
  hr
private theorem b6r1_02bbabaa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 5
      48 1
      89 4 b6r1_02bbabaa_od5_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od5_269 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_02bbabaa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 5
      48 1
      6 1 b6r1_02bbabaa_od5_boxes = true :=
  b6r1_02bbabaa_od5_ok_s0 <|
  b6r1_02bbabaa_od5_ok_s1 <|
  b6r1_02bbabaa_od5_ok_s2 <|
  b6r1_02bbabaa_od5_ok_s3 <|
  b6r1_02bbabaa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
