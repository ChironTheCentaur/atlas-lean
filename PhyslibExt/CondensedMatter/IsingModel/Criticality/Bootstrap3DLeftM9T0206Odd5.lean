/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0206Core

/-!
# Mixed Odd Chunk 5 for `[0.516,0.517]x[1.387,1.3875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t02_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_06_od5_0 :
    m9t02_06_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_1 :
    m9t02_06_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_2 :
    m9t02_06_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_3 :
    m9t02_06_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_4 :
    m9t02_06_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_5 :
    m9t02_06_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_6 :
    m9t02_06_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_7 :
    m9t02_06_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_8 :
    m9t02_06_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_9 :
    m9t02_06_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_10 :
    m9t02_06_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_11 :
    m9t02_06_odBoxOk 5
      ⟨408, 409, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_12 :
    m9t02_06_odBoxOk 5
      ⟨409, 410, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_13 :
    m9t02_06_odBoxOk 5
      ⟨820, 821, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_14 :
    m9t02_06_odBoxOk 5
      ⟨821, 822, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_15 :
    m9t02_06_odBoxOk 5
      ⟨822, 823, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_16 :
    m9t02_06_odBoxOk 5
      ⟨823, 824, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_17 :
    m9t02_06_odBoxOk 5
      ⟨824, 825, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_18 :
    m9t02_06_odBoxOk 5
      ⟨825, 826, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_19 :
    m9t02_06_odBoxOk 5
      ⟨826, 827, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_20 :
    m9t02_06_odBoxOk 5
      ⟨827, 828, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_21 :
    m9t02_06_odBoxOk 5
      ⟨828, 829, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_22 :
    m9t02_06_odBoxOk 5
      ⟨829, 830, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_23 :
    m9t02_06_odBoxOk 5
      ⟨415, 416, 64, 42, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_24 :
    m9t02_06_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_25 :
    m9t02_06_odBoxOk 5
      ⟨833, 834, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_26 :
    m9t02_06_odBoxOk 5
      ⟨834, 835, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_27 :
    m9t02_06_odBoxOk 5
      ⟨835, 836, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_28 :
    m9t02_06_odBoxOk 5
      ⟨836, 837, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_29 :
    m9t02_06_odBoxOk 5
      ⟨837, 838, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_30 :
    m9t02_06_odBoxOk 5
      ⟨419, 420, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_31 :
    m9t02_06_odBoxOk 5
      ⟨420, 421, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_32 :
    m9t02_06_odBoxOk 5
      ⟨421, 422, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_33 :
    m9t02_06_odBoxOk 5
      ⟨422, 423, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_34 :
    m9t02_06_odBoxOk 5
      ⟨423, 424, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_35 :
    m9t02_06_odBoxOk 5
      ⟨424, 425, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_36 :
    m9t02_06_odBoxOk 5
      ⟨425, 426, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_37 :
    m9t02_06_odBoxOk 5
      ⟨426, 427, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_38 :
    m9t02_06_odBoxOk 5
      ⟨427, 428, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_39 :
    m9t02_06_odBoxOk 5
      ⟨428, 429, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_40 :
    m9t02_06_odBoxOk 5
      ⟨429, 430, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_41 :
    m9t02_06_odBoxOk 5
      ⟨430, 431, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_42 :
    m9t02_06_odBoxOk 5
      ⟨431, 432, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_43 :
    m9t02_06_odBoxOk 5
      ⟨432, 433, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_44 :
    m9t02_06_odBoxOk 5
      ⟨433, 434, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_45 :
    m9t02_06_odBoxOk 5
      ⟨434, 435, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_46 :
    m9t02_06_odBoxOk 5
      ⟨435, 436, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_47 :
    m9t02_06_odBoxOk 5
      ⟨436, 437, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_48 :
    m9t02_06_odBoxOk 5
      ⟨874, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_49 :
    m9t02_06_odBoxOk 5
      ⟨875, 876, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_50 :
    m9t02_06_odBoxOk 5
      ⟨876, 877, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_51 :
    m9t02_06_odBoxOk 5
      ⟨877, 878, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_52 :
    m9t02_06_odBoxOk 5
      ⟨878, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_53 :
    m9t02_06_odBoxOk 5
      ⟨879, 880, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_54 :
    m9t02_06_odBoxOk 5
      ⟨880, 881, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_55 :
    m9t02_06_odBoxOk 5
      ⟨881, 882, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_56 :
    m9t02_06_odBoxOk 5
      ⟨882, 883, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_57 :
    m9t02_06_odBoxOk 5
      ⟨883, 884, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_58 :
    m9t02_06_odBoxOk 5
      ⟨1768, 1769, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_59 :
    m9t02_06_odBoxOk 5
      ⟨1769, 1770, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_60 :
    m9t02_06_odBoxOk 5
      ⟨1770, 1771, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_61 :
    m9t02_06_odBoxOk 5
      ⟨1771, 1772, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_62 :
    m9t02_06_odBoxOk 5
      ⟨1772, 1773, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_63 :
    m9t02_06_odBoxOk 5
      ⟨1773, 1774, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_64 :
    m9t02_06_odBoxOk 5
      ⟨1774, 1775, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_65 :
    m9t02_06_odBoxOk 5
      ⟨1775, 1776, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_66 :
    m9t02_06_odBoxOk 5
      ⟨1776, 1777, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_67 :
    m9t02_06_odBoxOk 5
      ⟨1777, 1778, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_68 :
    m9t02_06_odBoxOk 5
      ⟨1778, 1779, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_69 :
    m9t02_06_odBoxOk 5
      ⟨1779, 1780, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_70 :
    m9t02_06_odBoxOk 5
      ⟨1780, 1781, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_71 :
    m9t02_06_odBoxOk 5
      ⟨1781, 1783, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_72 :
    m9t02_06_odBoxOk 5
      ⟨1783, 1785, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_73 :
    m9t02_06_odBoxOk 5
      ⟨1785, 1787, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_74 :
    m9t02_06_odBoxOk 5
      ⟨1787, 1789, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_75 :
    m9t02_06_odBoxOk 5
      ⟨1789, 1791, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_76 :
    m9t02_06_odBoxOk 5
      ⟨1791, 1793, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_77 :
    m9t02_06_odBoxOk 5
      ⟨1793, 1795, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_78 :
    m9t02_06_odBoxOk 5
      ⟨1795, 1799, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_79 :
    m9t02_06_odBoxOk 5
      ⟨1799, 1803, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_80 :
    m9t02_06_odBoxOk 5
      ⟨1803, 1807, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_81 :
    m9t02_06_odBoxOk 5
      ⟨1807, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_82 :
    m9t02_06_odBoxOk 5
      ⟨1811, 1815, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_83 :
    m9t02_06_odBoxOk 5
      ⟨1815, 1819, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_84 :
    m9t02_06_odBoxOk 5
      ⟨1819, 1823, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_85 :
    m9t02_06_odBoxOk 5
      ⟨1823, 1831, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_86 :
    m9t02_06_odBoxOk 5
      ⟨1831, 1839, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_87 :
    m9t02_06_odBoxOk 5
      ⟨1839, 1847, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_88 :
    m9t02_06_odBoxOk 5
      ⟨1847, 1855, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_89 :
    m9t02_06_odBoxOk 5
      ⟨1855, 1863, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_90 :
    m9t02_06_odBoxOk 5
      ⟨1863, 1871, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_91 :
    m9t02_06_odBoxOk 5
      ⟨1871, 1879, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_92 :
    m9t02_06_odBoxOk 5
      ⟨1879, 1887, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_93 :
    m9t02_06_odBoxOk 5
      ⟨1887, 1903, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_94 :
    m9t02_06_odBoxOk 5
      ⟨1903, 1919, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_95 :
    m9t02_06_odBoxOk 5
      ⟨1919, 1935, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_96 :
    m9t02_06_odBoxOk 5
      ⟨1935, 1951, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_97 :
    m9t02_06_odBoxOk 5
      ⟨1951, 1967, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_98 :
    m9t02_06_odBoxOk 5
      ⟨1967, 1983, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_99 :
    m9t02_06_odBoxOk 5
      ⟨1983, 1999, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_100 :
    m9t02_06_odBoxOk 5
      ⟨1999, 2015, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_101 :
    m9t02_06_odBoxOk 5
      ⟨2015, 2047, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_102 :
    m9t02_06_odBoxOk 5
      ⟨2047, 2079, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_103 :
    m9t02_06_odBoxOk 5
      ⟨2079, 2111, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_104 :
    m9t02_06_odBoxOk 5
      ⟨2111, 2143, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_105 :
    m9t02_06_odBoxOk 5
      ⟨2143, 2175, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_106 :
    m9t02_06_odBoxOk 5
      ⟨2175, 2207, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_107 :
    m9t02_06_odBoxOk 5
      ⟨2207, 2239, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_108 :
    m9t02_06_odBoxOk 5
      ⟨2239, 2271, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_109 :
    m9t02_06_odBoxOk 5
      ⟨2271, 2303, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_110 :
    m9t02_06_odBoxOk 5
      ⟨2303, 2335, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_111 :
    m9t02_06_odBoxOk 5
      ⟨2335, 2399, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_112 :
    m9t02_06_odBoxOk 5
      ⟨2399, 2463, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_113 :
    m9t02_06_odBoxOk 5
      ⟨2463, 2527, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_114 :
    m9t02_06_odBoxOk 5
      ⟨2527, 2591, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_115 :
    m9t02_06_odBoxOk 5
      ⟨2591, 2655, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_116 :
    m9t02_06_odBoxOk 5
      ⟨2655, 2719, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_117 :
    m9t02_06_odBoxOk 5
      ⟨2719, 2783, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_118 :
    m9t02_06_odBoxOk 5
      ⟨2783, 2847, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_119 :
    m9t02_06_odBoxOk 5
      ⟨2847, 2911, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_120 :
    m9t02_06_odBoxOk 5
      ⟨2911, 2975, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_121 :
    m9t02_06_odBoxOk 5
      ⟨2975, 3039, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_122 :
    m9t02_06_odBoxOk 5
      ⟨3039, 3103, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_123 :
    m9t02_06_odBoxOk 5
      ⟨3103, 3167, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_124 :
    m9t02_06_odBoxOk 5
      ⟨3167, 3231, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_125 :
    m9t02_06_odBoxOk 5
      ⟨3231, 3295, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_126 :
    m9t02_06_odBoxOk 5
      ⟨3295, 3423, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_127 :
    m9t02_06_odBoxOk 5
      ⟨3423, 3551, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_128 :
    m9t02_06_odBoxOk 5
      ⟨3551, 3679, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_129 :
    m9t02_06_odBoxOk 5
      ⟨3679, 3807, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_130 :
    m9t02_06_odBoxOk 5
      ⟨3807, 3935, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_131 :
    m9t02_06_odBoxOk 5
      ⟨3935, 4063, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_132 :
    m9t02_06_odBoxOk 5
      ⟨4063, 4191, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_133 :
    m9t02_06_odBoxOk 5
      ⟨4191, 4319, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_134 :
    m9t02_06_odBoxOk 5
      ⟨4319, 4447, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_135 :
    m9t02_06_odBoxOk 5
      ⟨4447, 4575, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_136 :
    m9t02_06_odBoxOk 5
      ⟨4575, 4703, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_137 :
    m9t02_06_odBoxOk 5
      ⟨4703, 4831, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_138 :
    m9t02_06_odBoxOk 5
      ⟨4831, 4959, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_139 :
    m9t02_06_odBoxOk 5
      ⟨4959, 5087, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_140 :
    m9t02_06_odBoxOk 5
      ⟨5087, 5215, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_141 :
    m9t02_06_odBoxOk 5
      ⟨5215, 5343, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_142 :
    m9t02_06_odBoxOk 5
      ⟨5343, 5599, 256, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_143 :
    m9t02_06_odBoxOk 5
      ⟨5599, 5855, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_144 :
    m9t02_06_odBoxOk 5
      ⟨5855, 6111, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_145 :
    m9t02_06_odBoxOk 5
      ⟨6111, 6367, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_146 :
    m9t02_06_odBoxOk 5
      ⟨6367, 6623, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_147 :
    m9t02_06_odBoxOk 5
      ⟨6623, 6879, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_148 :
    m9t02_06_odBoxOk 5
      ⟨6879, 7135, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_149 :
    m9t02_06_odBoxOk 5
      ⟨7135, 7391, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_150 :
    m9t02_06_odBoxOk 5
      ⟨7391, 7647, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_151 :
    m9t02_06_odBoxOk 5
      ⟨7647, 7903, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_152 :
    m9t02_06_odBoxOk 5
      ⟨7903, 8159, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_153 :
    m9t02_06_odBoxOk 5
      ⟨8159, 8415, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_154 :
    m9t02_06_odBoxOk 5
      ⟨8415, 8671, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_155 :
    m9t02_06_odBoxOk 5
      ⟨8671, 9183, 256, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_156 :
    m9t02_06_odBoxOk 5
      ⟨9183, 9695, 256, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_157 :
    m9t02_06_odBoxOk 5
      ⟨9695, 10207, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_158 :
    m9t02_06_odBoxOk 5
      ⟨10207, 10719, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_159 :
    m9t02_06_odBoxOk 5
      ⟨10719, 11231, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_160 :
    m9t02_06_odBoxOk 5
      ⟨11231, 11743, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_161 :
    m9t02_06_odBoxOk 5
      ⟨11743, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 5
      48 1
      1770 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 5
      48 1
      6 1 (m9t02_06_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_59 <|
  hr
private theorem m9t02_06_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 5
      48 1
      2911 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 5
      48 1
      1770 256 (m9t02_06_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_119 <|
  hr
private theorem m9t02_06_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 5
      48 1
      2911 256 m9t02_06_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od5_161 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_06_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 5
      48 1
      6 1 m9t02_06_od5_boxes = true :=
  m9t02_06_od5_ok_s0 <|
  m9t02_06_od5_ok_s1 <|
  m9t02_06_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
