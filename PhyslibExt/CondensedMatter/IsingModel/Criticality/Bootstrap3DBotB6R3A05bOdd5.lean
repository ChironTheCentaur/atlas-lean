/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A05bCore

/-!
# Mixed Odd Chunk 5 for `[0.517525,0.5177]x[1.39825,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r3a_05b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_05b_od5_0 :
    b6r3a_05b_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_1 :
    b6r3a_05b_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_2 :
    b6r3a_05b_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_3 :
    b6r3a_05b_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_4 :
    b6r3a_05b_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_5 :
    b6r3a_05b_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_6 :
    b6r3a_05b_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_7 :
    b6r3a_05b_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_8 :
    b6r3a_05b_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_9 :
    b6r3a_05b_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_10 :
    b6r3a_05b_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_11 :
    b6r3a_05b_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_12 :
    b6r3a_05b_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_13 :
    b6r3a_05b_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_14 :
    b6r3a_05b_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_15 :
    b6r3a_05b_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_16 :
    b6r3a_05b_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_17 :
    b6r3a_05b_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_18 :
    b6r3a_05b_odBoxOk 5
      ⟨833, 834, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_19 :
    b6r3a_05b_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_20 :
    b6r3a_05b_odBoxOk 5
      ⟨835, 836, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_21 :
    b6r3a_05b_odBoxOk 5
      ⟨836, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_22 :
    b6r3a_05b_odBoxOk 5
      ⟨837, 838, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_23 :
    b6r3a_05b_odBoxOk 5
      ⟨838, 839, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_24 :
    b6r3a_05b_odBoxOk 5
      ⟨839, 840, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_25 :
    b6r3a_05b_odBoxOk 5
      ⟨840, 841, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_26 :
    b6r3a_05b_odBoxOk 5
      ⟨1682, 1683, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_27 :
    b6r3a_05b_odBoxOk 5
      ⟨1683, 1684, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_28 :
    b6r3a_05b_odBoxOk 5
      ⟨1684, 1685, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_29 :
    b6r3a_05b_odBoxOk 5
      ⟨1685, 1686, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_30 :
    b6r3a_05b_odBoxOk 5
      ⟨1686, 1687, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_31 :
    b6r3a_05b_odBoxOk 5
      ⟨1687, 1688, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_32 :
    b6r3a_05b_odBoxOk 5
      ⟨1688, 1689, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_33 :
    b6r3a_05b_odBoxOk 5
      ⟨1689, 1690, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_34 :
    b6r3a_05b_odBoxOk 5
      ⟨1690, 1691, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_35 :
    b6r3a_05b_odBoxOk 5
      ⟨1691, 1692, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_36 :
    b6r3a_05b_odBoxOk 5
      ⟨1692, 1693, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_37 :
    b6r3a_05b_odBoxOk 5
      ⟨1693, 1694, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_38 :
    b6r3a_05b_odBoxOk 5
      ⟨1694, 1695, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_39 :
    b6r3a_05b_odBoxOk 5
      ⟨1695, 1696, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_40 :
    b6r3a_05b_odBoxOk 5
      ⟨1696, 1697, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_41 :
    b6r3a_05b_odBoxOk 5
      ⟨1697, 1698, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_42 :
    b6r3a_05b_odBoxOk 5
      ⟨1698, 1699, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_43 :
    b6r3a_05b_odBoxOk 5
      ⟨1699, 1700, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_44 :
    b6r3a_05b_odBoxOk 5
      ⟨1700, 1701, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_45 :
    b6r3a_05b_odBoxOk 5
      ⟨1701, 1702, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_46 :
    b6r3a_05b_odBoxOk 5
      ⟨1702, 1703, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_47 :
    b6r3a_05b_odBoxOk 5
      ⟨1703, 1704, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_48 :
    b6r3a_05b_odBoxOk 5
      ⟨1704, 1705, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_49 :
    b6r3a_05b_odBoxOk 5
      ⟨1705, 1706, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_50 :
    b6r3a_05b_odBoxOk 5
      ⟨1706, 1707, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_51 :
    b6r3a_05b_odBoxOk 5
      ⟨1707, 1708, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_52 :
    b6r3a_05b_odBoxOk 5
      ⟨1708, 1709, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_53 :
    b6r3a_05b_odBoxOk 5
      ⟨1709, 1710, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_54 :
    b6r3a_05b_odBoxOk 5
      ⟨855, 856, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_55 :
    b6r3a_05b_odBoxOk 5
      ⟨856, 857, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_56 :
    b6r3a_05b_odBoxOk 5
      ⟨857, 858, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_57 :
    b6r3a_05b_odBoxOk 5
      ⟨858, 859, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_58 :
    b6r3a_05b_odBoxOk 5
      ⟨859, 860, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_59 :
    b6r3a_05b_odBoxOk 5
      ⟨860, 861, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_60 :
    b6r3a_05b_odBoxOk 5
      ⟨861, 862, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_61 :
    b6r3a_05b_odBoxOk 5
      ⟨862, 863, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_62 :
    b6r3a_05b_odBoxOk 5
      ⟨863, 864, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_63 :
    b6r3a_05b_odBoxOk 5
      ⟨864, 865, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_64 :
    b6r3a_05b_odBoxOk 5
      ⟨865, 866, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_65 :
    b6r3a_05b_odBoxOk 5
      ⟨866, 867, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_66 :
    b6r3a_05b_odBoxOk 5
      ⟨867, 868, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_67 :
    b6r3a_05b_odBoxOk 5
      ⟨868, 869, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_68 :
    b6r3a_05b_odBoxOk 5
      ⟨869, 870, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_69 :
    b6r3a_05b_odBoxOk 5
      ⟨870, 871, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_70 :
    b6r3a_05b_odBoxOk 5
      ⟨871, 872, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_71 :
    b6r3a_05b_odBoxOk 5
      ⟨872, 873, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_72 :
    b6r3a_05b_odBoxOk 5
      ⟨873, 874, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_73 :
    b6r3a_05b_odBoxOk 5
      ⟨874, 875, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_74 :
    b6r3a_05b_odBoxOk 5
      ⟨875, 876, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_75 :
    b6r3a_05b_odBoxOk 5
      ⟨876, 877, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_76 :
    b6r3a_05b_odBoxOk 5
      ⟨877, 878, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_77 :
    b6r3a_05b_odBoxOk 5
      ⟨878, 879, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_78 :
    b6r3a_05b_odBoxOk 5
      ⟨879, 880, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_79 :
    b6r3a_05b_odBoxOk 5
      ⟨880, 881, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_80 :
    b6r3a_05b_odBoxOk 5
      ⟨881, 882, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_81 :
    b6r3a_05b_odBoxOk 5
      ⟨882, 883, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_82 :
    b6r3a_05b_odBoxOk 5
      ⟨883, 884, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_83 :
    b6r3a_05b_odBoxOk 5
      ⟨884, 885, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_84 :
    b6r3a_05b_odBoxOk 5
      ⟨885, 886, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_85 :
    b6r3a_05b_odBoxOk 5
      ⟨886, 887, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_86 :
    b6r3a_05b_odBoxOk 5
      ⟨887, 888, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_87 :
    b6r3a_05b_odBoxOk 5
      ⟨888, 889, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_88 :
    b6r3a_05b_odBoxOk 5
      ⟨889, 890, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_89 :
    b6r3a_05b_odBoxOk 5
      ⟨890, 891, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_90 :
    b6r3a_05b_odBoxOk 5
      ⟨891, 892, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_91 :
    b6r3a_05b_odBoxOk 5
      ⟨892, 893, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_92 :
    b6r3a_05b_odBoxOk 5
      ⟨893, 894, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_93 :
    b6r3a_05b_odBoxOk 5
      ⟨894, 895, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_94 :
    b6r3a_05b_odBoxOk 5
      ⟨1790, 1791, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_95 :
    b6r3a_05b_odBoxOk 5
      ⟨1791, 1792, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_96 :
    b6r3a_05b_odBoxOk 5
      ⟨1792, 1793, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_97 :
    b6r3a_05b_odBoxOk 5
      ⟨1793, 1794, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_98 :
    b6r3a_05b_odBoxOk 5
      ⟨1794, 1795, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_99 :
    b6r3a_05b_odBoxOk 5
      ⟨1795, 1796, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_100 :
    b6r3a_05b_odBoxOk 5
      ⟨1796, 1797, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_101 :
    b6r3a_05b_odBoxOk 5
      ⟨1797, 1798, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_102 :
    b6r3a_05b_odBoxOk 5
      ⟨1798, 1799, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_103 :
    b6r3a_05b_odBoxOk 5
      ⟨1799, 1800, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_104 :
    b6r3a_05b_odBoxOk 5
      ⟨1800, 1801, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_105 :
    b6r3a_05b_odBoxOk 5
      ⟨1801, 1802, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_106 :
    b6r3a_05b_odBoxOk 5
      ⟨1802, 1803, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_107 :
    b6r3a_05b_odBoxOk 5
      ⟨1803, 1804, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_108 :
    b6r3a_05b_odBoxOk 5
      ⟨1804, 1805, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_109 :
    b6r3a_05b_odBoxOk 5
      ⟨1805, 1806, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_110 :
    b6r3a_05b_odBoxOk 5
      ⟨1806, 1807, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_111 :
    b6r3a_05b_odBoxOk 5
      ⟨1807, 1808, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_112 :
    b6r3a_05b_odBoxOk 5
      ⟨1808, 1809, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_113 :
    b6r3a_05b_odBoxOk 5
      ⟨1809, 1810, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_114 :
    b6r3a_05b_odBoxOk 5
      ⟨1810, 1811, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_115 :
    b6r3a_05b_odBoxOk 5
      ⟨1811, 1812, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_116 :
    b6r3a_05b_odBoxOk 5
      ⟨1812, 1813, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_117 :
    b6r3a_05b_odBoxOk 5
      ⟨1813, 1815, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_118 :
    b6r3a_05b_odBoxOk 5
      ⟨1815, 1817, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_119 :
    b6r3a_05b_odBoxOk 5
      ⟨1817, 1819, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_120 :
    b6r3a_05b_odBoxOk 5
      ⟨1819, 1821, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_121 :
    b6r3a_05b_odBoxOk 5
      ⟨1821, 1823, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_122 :
    b6r3a_05b_odBoxOk 5
      ⟨1823, 1825, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_123 :
    b6r3a_05b_odBoxOk 5
      ⟨1825, 1827, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_124 :
    b6r3a_05b_odBoxOk 5
      ⟨1827, 1829, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_125 :
    b6r3a_05b_odBoxOk 5
      ⟨1829, 1831, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_126 :
    b6r3a_05b_odBoxOk 5
      ⟨1831, 1833, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_127 :
    b6r3a_05b_odBoxOk 5
      ⟨1833, 1835, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_128 :
    b6r3a_05b_odBoxOk 5
      ⟨1835, 1837, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_129 :
    b6r3a_05b_odBoxOk 5
      ⟨1837, 1839, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_130 :
    b6r3a_05b_odBoxOk 5
      ⟨1839, 1841, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_131 :
    b6r3a_05b_odBoxOk 5
      ⟨1841, 1843, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_132 :
    b6r3a_05b_odBoxOk 5
      ⟨1843, 1847, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_133 :
    b6r3a_05b_odBoxOk 5
      ⟨1847, 1851, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_134 :
    b6r3a_05b_odBoxOk 5
      ⟨1851, 1855, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_135 :
    b6r3a_05b_odBoxOk 5
      ⟨1855, 1859, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_136 :
    b6r3a_05b_odBoxOk 5
      ⟨1859, 1863, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_137 :
    b6r3a_05b_odBoxOk 5
      ⟨1863, 1867, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_138 :
    b6r3a_05b_odBoxOk 5
      ⟨1867, 1871, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_139 :
    b6r3a_05b_odBoxOk 5
      ⟨1871, 1875, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_140 :
    b6r3a_05b_odBoxOk 5
      ⟨1875, 1879, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_141 :
    b6r3a_05b_odBoxOk 5
      ⟨1879, 1883, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_142 :
    b6r3a_05b_odBoxOk 5
      ⟨1883, 1887, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_143 :
    b6r3a_05b_odBoxOk 5
      ⟨1887, 1891, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_144 :
    b6r3a_05b_odBoxOk 5
      ⟨1891, 1895, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_145 :
    b6r3a_05b_odBoxOk 5
      ⟨1895, 1899, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_146 :
    b6r3a_05b_odBoxOk 5
      ⟨1899, 1907, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_147 :
    b6r3a_05b_odBoxOk 5
      ⟨1907, 1915, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_148 :
    b6r3a_05b_odBoxOk 5
      ⟨1915, 1923, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_149 :
    b6r3a_05b_odBoxOk 5
      ⟨1923, 1931, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_150 :
    b6r3a_05b_odBoxOk 5
      ⟨1931, 1939, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_151 :
    b6r3a_05b_odBoxOk 5
      ⟨1939, 1947, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_152 :
    b6r3a_05b_odBoxOk 5
      ⟨1947, 1955, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_153 :
    b6r3a_05b_odBoxOk 5
      ⟨1955, 1963, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_154 :
    b6r3a_05b_odBoxOk 5
      ⟨1963, 1971, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_155 :
    b6r3a_05b_odBoxOk 5
      ⟨1971, 1979, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_156 :
    b6r3a_05b_odBoxOk 5
      ⟨1979, 1987, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_157 :
    b6r3a_05b_odBoxOk 5
      ⟨1987, 1995, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_158 :
    b6r3a_05b_odBoxOk 5
      ⟨1995, 2003, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_159 :
    b6r3a_05b_odBoxOk 5
      ⟨2003, 2011, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_160 :
    b6r3a_05b_odBoxOk 5
      ⟨2011, 2019, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_161 :
    b6r3a_05b_odBoxOk 5
      ⟨2019, 2035, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_162 :
    b6r3a_05b_odBoxOk 5
      ⟨2035, 2051, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_163 :
    b6r3a_05b_odBoxOk 5
      ⟨2051, 2067, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_164 :
    b6r3a_05b_odBoxOk 5
      ⟨2067, 2083, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_165 :
    b6r3a_05b_odBoxOk 5
      ⟨2083, 2099, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_166 :
    b6r3a_05b_odBoxOk 5
      ⟨2099, 2115, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_167 :
    b6r3a_05b_odBoxOk 5
      ⟨2115, 2131, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_168 :
    b6r3a_05b_odBoxOk 5
      ⟨2131, 2147, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_169 :
    b6r3a_05b_odBoxOk 5
      ⟨2147, 2163, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_170 :
    b6r3a_05b_odBoxOk 5
      ⟨2163, 2179, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_171 :
    b6r3a_05b_odBoxOk 5
      ⟨2179, 2195, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_172 :
    b6r3a_05b_odBoxOk 5
      ⟨2195, 2211, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_173 :
    b6r3a_05b_odBoxOk 5
      ⟨2211, 2227, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_174 :
    b6r3a_05b_odBoxOk 5
      ⟨2227, 2243, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_175 :
    b6r3a_05b_odBoxOk 5
      ⟨2243, 2259, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_176 :
    b6r3a_05b_odBoxOk 5
      ⟨2259, 2275, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_177 :
    b6r3a_05b_odBoxOk 5
      ⟨2275, 2291, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_178 :
    b6r3a_05b_odBoxOk 5
      ⟨2291, 2307, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_179 :
    b6r3a_05b_odBoxOk 5
      ⟨2307, 2339, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_180 :
    b6r3a_05b_odBoxOk 5
      ⟨2339, 2371, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_181 :
    b6r3a_05b_odBoxOk 5
      ⟨2371, 2403, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_182 :
    b6r3a_05b_odBoxOk 5
      ⟨2403, 2435, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_183 :
    b6r3a_05b_odBoxOk 5
      ⟨2435, 2467, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_184 :
    b6r3a_05b_odBoxOk 5
      ⟨2467, 2499, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_185 :
    b6r3a_05b_odBoxOk 5
      ⟨2499, 2531, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_186 :
    b6r3a_05b_odBoxOk 5
      ⟨2531, 2563, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_187 :
    b6r3a_05b_odBoxOk 5
      ⟨2563, 2595, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_188 :
    b6r3a_05b_odBoxOk 5
      ⟨2595, 2627, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_189 :
    b6r3a_05b_odBoxOk 5
      ⟨2627, 2659, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_190 :
    b6r3a_05b_odBoxOk 5
      ⟨2659, 2691, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_191 :
    b6r3a_05b_odBoxOk 5
      ⟨2691, 2723, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_192 :
    b6r3a_05b_odBoxOk 5
      ⟨2723, 2755, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_193 :
    b6r3a_05b_odBoxOk 5
      ⟨2755, 2787, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_194 :
    b6r3a_05b_odBoxOk 5
      ⟨2787, 2819, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_195 :
    b6r3a_05b_odBoxOk 5
      ⟨2819, 2851, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_196 :
    b6r3a_05b_odBoxOk 5
      ⟨2851, 2883, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_197 :
    b6r3a_05b_odBoxOk 5
      ⟨2883, 2915, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_198 :
    b6r3a_05b_odBoxOk 5
      ⟨2915, 2947, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_199 :
    b6r3a_05b_odBoxOk 5
      ⟨2947, 2979, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_200 :
    b6r3a_05b_odBoxOk 5
      ⟨2979, 3011, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_201 :
    b6r3a_05b_odBoxOk 5
      ⟨3011, 3043, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_202 :
    b6r3a_05b_odBoxOk 5
      ⟨3043, 3075, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_203 :
    b6r3a_05b_odBoxOk 5
      ⟨3075, 3107, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_204 :
    b6r3a_05b_odBoxOk 5
      ⟨3107, 3139, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_205 :
    b6r3a_05b_odBoxOk 5
      ⟨3139, 3171, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_206 :
    b6r3a_05b_odBoxOk 5
      ⟨3171, 3203, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_207 :
    b6r3a_05b_odBoxOk 5
      ⟨3203, 3267, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_208 :
    b6r3a_05b_odBoxOk 5
      ⟨3267, 3331, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_209 :
    b6r3a_05b_odBoxOk 5
      ⟨3331, 3395, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_210 :
    b6r3a_05b_odBoxOk 5
      ⟨3395, 3459, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_211 :
    b6r3a_05b_odBoxOk 5
      ⟨3459, 3523, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_212 :
    b6r3a_05b_odBoxOk 5
      ⟨3523, 3587, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_213 :
    b6r3a_05b_odBoxOk 5
      ⟨3587, 3651, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_214 :
    b6r3a_05b_odBoxOk 5
      ⟨3651, 3715, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_215 :
    b6r3a_05b_odBoxOk 5
      ⟨3715, 3779, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_216 :
    b6r3a_05b_odBoxOk 5
      ⟨3779, 3843, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_217 :
    b6r3a_05b_odBoxOk 5
      ⟨3843, 3907, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_218 :
    b6r3a_05b_odBoxOk 5
      ⟨3907, 3971, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_219 :
    b6r3a_05b_odBoxOk 5
      ⟨3971, 4035, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_220 :
    b6r3a_05b_odBoxOk 5
      ⟨4035, 4099, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_221 :
    b6r3a_05b_odBoxOk 5
      ⟨4099, 4163, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_222 :
    b6r3a_05b_odBoxOk 5
      ⟨4163, 4227, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_223 :
    b6r3a_05b_odBoxOk 5
      ⟨4227, 4291, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_224 :
    b6r3a_05b_odBoxOk 5
      ⟨4291, 4355, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_225 :
    b6r3a_05b_odBoxOk 5
      ⟨4355, 4419, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_226 :
    b6r3a_05b_odBoxOk 5
      ⟨4419, 4483, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_227 :
    b6r3a_05b_odBoxOk 5
      ⟨4483, 4547, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_228 :
    b6r3a_05b_odBoxOk 5
      ⟨4547, 4611, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_229 :
    b6r3a_05b_odBoxOk 5
      ⟨4611, 4739, 256, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_230 :
    b6r3a_05b_odBoxOk 5
      ⟨4739, 4867, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_231 :
    b6r3a_05b_odBoxOk 5
      ⟨4867, 4995, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_232 :
    b6r3a_05b_odBoxOk 5
      ⟨4995, 5123, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_233 :
    b6r3a_05b_odBoxOk 5
      ⟨5123, 5251, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_234 :
    b6r3a_05b_odBoxOk 5
      ⟨5251, 5379, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_235 :
    b6r3a_05b_odBoxOk 5
      ⟨5379, 5507, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_236 :
    b6r3a_05b_odBoxOk 5
      ⟨5507, 5635, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_237 :
    b6r3a_05b_odBoxOk 5
      ⟨5635, 5763, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_238 :
    b6r3a_05b_odBoxOk 5
      ⟨5763, 5891, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_239 :
    b6r3a_05b_odBoxOk 5
      ⟨5891, 6019, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_240 :
    b6r3a_05b_odBoxOk 5
      ⟨6019, 6147, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_241 :
    b6r3a_05b_odBoxOk 5
      ⟨6147, 6275, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_242 :
    b6r3a_05b_odBoxOk 5
      ⟨6275, 6403, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_243 :
    b6r3a_05b_odBoxOk 5
      ⟨6403, 6531, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_244 :
    b6r3a_05b_odBoxOk 5
      ⟨6531, 6659, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_245 :
    b6r3a_05b_odBoxOk 5
      ⟨6659, 6787, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_246 :
    b6r3a_05b_odBoxOk 5
      ⟨6787, 6915, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_247 :
    b6r3a_05b_odBoxOk 5
      ⟨6915, 7171, 256, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_248 :
    b6r3a_05b_odBoxOk 5
      ⟨7171, 7427, 256, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_249 :
    b6r3a_05b_odBoxOk 5
      ⟨7427, 7683, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_250 :
    b6r3a_05b_odBoxOk 5
      ⟨7683, 7939, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_251 :
    b6r3a_05b_odBoxOk 5
      ⟨7939, 8195, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_252 :
    b6r3a_05b_odBoxOk 5
      ⟨8195, 8451, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_253 :
    b6r3a_05b_odBoxOk 5
      ⟨8451, 8707, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_254 :
    b6r3a_05b_odBoxOk 5
      ⟨8707, 8963, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_255 :
    b6r3a_05b_odBoxOk 5
      ⟨8963, 9219, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_256 :
    b6r3a_05b_odBoxOk 5
      ⟨9219, 9475, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_257 :
    b6r3a_05b_odBoxOk 5
      ⟨9475, 9731, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_258 :
    b6r3a_05b_odBoxOk 5
      ⟨9731, 9987, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_259 :
    b6r3a_05b_odBoxOk 5
      ⟨9987, 10243, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_260 :
    b6r3a_05b_odBoxOk 5
      ⟨10243, 10499, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_261 :
    b6r3a_05b_odBoxOk 5
      ⟨10499, 10755, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_262 :
    b6r3a_05b_odBoxOk 5
      ⟨10755, 11011, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_263 :
    b6r3a_05b_odBoxOk 5
      ⟨11011, 11267, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_264 :
    b6r3a_05b_odBoxOk 5
      ⟨11267, 11523, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_265 :
    b6r3a_05b_odBoxOk 5
      ⟨11523, 12035, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_266 :
    b6r3a_05b_odBoxOk 5
      ⟨12035, 12288, 256, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05b_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 5
      48 1
      861 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 5
      48 1
      6 1 (b6r3a_05b_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_59 <|
  hr
private theorem b6r3a_05b_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 5
      48 1
      1819 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 5
      48 1
      861 128 (b6r3a_05b_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_119 <|
  hr
private theorem b6r3a_05b_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 5
      48 1
      2339 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 5
      48 1
      1819 256 (b6r3a_05b_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_179 <|
  hr
private theorem b6r3a_05b_od5_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 5
      48 1
      6019 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 5
      48 1
      2339 256 (b6r3a_05b_od5_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_239 <|
  hr
private theorem b6r3a_05b_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 5
      48 1
      6019 256 b6r3a_05b_od5_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05b_od5_266 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_05b_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05b_pPos b6r3a_05b_pNeg b6r3a_05b_pPosCol b6r3a_05b_pNegCol
      20701 20708 55930 55940 40000 5
      48 1
      6 1 b6r3a_05b_od5_boxes = true :=
  b6r3a_05b_od5_ok_s0 <|
  b6r3a_05b_od5_ok_s1 <|
  b6r3a_05b_od5_ok_s2 <|
  b6r3a_05b_od5_ok_s3 <|
  b6r3a_05b_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
