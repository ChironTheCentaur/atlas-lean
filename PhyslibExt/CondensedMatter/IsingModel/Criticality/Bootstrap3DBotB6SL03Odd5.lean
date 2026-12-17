/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL03Core

/-!
# Mixed Odd Chunk 5 for `[0.51805,0.5184]x[1.39675,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6sl_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_03_od5_0 :
    b6sl_03_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_1 :
    b6sl_03_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_2 :
    b6sl_03_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_3 :
    b6sl_03_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_4 :
    b6sl_03_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_5 :
    b6sl_03_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_6 :
    b6sl_03_odBoxOk 5
      ⟨400, 401, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_7 :
    b6sl_03_odBoxOk 5
      ⟨401, 402, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_8 :
    b6sl_03_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_9 :
    b6sl_03_odBoxOk 5
      ⟨403, 404, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_10 :
    b6sl_03_odBoxOk 5
      ⟨404, 405, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_11 :
    b6sl_03_odBoxOk 5
      ⟨810, 811, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_12 :
    b6sl_03_odBoxOk 5
      ⟨811, 812, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_13 :
    b6sl_03_odBoxOk 5
      ⟨812, 813, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_14 :
    b6sl_03_odBoxOk 5
      ⟨813, 814, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_15 :
    b6sl_03_odBoxOk 5
      ⟨814, 815, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_16 :
    b6sl_03_odBoxOk 5
      ⟨815, 816, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_17 :
    b6sl_03_odBoxOk 5
      ⟨816, 817, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_18 :
    b6sl_03_odBoxOk 5
      ⟨817, 818, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_19 :
    b6sl_03_odBoxOk 5
      ⟨818, 819, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_20 :
    b6sl_03_odBoxOk 5
      ⟨819, 821, 128, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_21 :
    b6sl_03_odBoxOk 5
      ⟨821, 823, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_22 :
    b6sl_03_odBoxOk 5
      ⟨823, 825, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_23 :
    b6sl_03_odBoxOk 5
      ⟨825, 827, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_24 :
    b6sl_03_odBoxOk 5
      ⟨827, 829, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_25 :
    b6sl_03_odBoxOk 5
      ⟨829, 831, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_26 :
    b6sl_03_odBoxOk 5
      ⟨831, 833, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_27 :
    b6sl_03_odBoxOk 5
      ⟨833, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_28 :
    b6sl_03_odBoxOk 5
      ⟨835, 837, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_29 :
    b6sl_03_odBoxOk 5
      ⟨837, 839, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_30 :
    b6sl_03_odBoxOk 5
      ⟨839, 841, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_31 :
    b6sl_03_odBoxOk 5
      ⟨841, 843, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_32 :
    b6sl_03_odBoxOk 5
      ⟨843, 845, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_33 :
    b6sl_03_odBoxOk 5
      ⟨845, 847, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_34 :
    b6sl_03_odBoxOk 5
      ⟨847, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_35 :
    b6sl_03_odBoxOk 5
      ⟨849, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_36 :
    b6sl_03_odBoxOk 5
      ⟨851, 853, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_37 :
    b6sl_03_odBoxOk 5
      ⟨853, 855, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_38 :
    b6sl_03_odBoxOk 5
      ⟨855, 857, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_39 :
    b6sl_03_odBoxOk 5
      ⟨857, 859, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_40 :
    b6sl_03_odBoxOk 5
      ⟨859, 861, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_41 :
    b6sl_03_odBoxOk 5
      ⟨861, 863, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_42 :
    b6sl_03_odBoxOk 5
      ⟨863, 865, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_43 :
    b6sl_03_odBoxOk 5
      ⟨865, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_44 :
    b6sl_03_odBoxOk 5
      ⟨867, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_45 :
    b6sl_03_odBoxOk 5
      ⟨869, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_46 :
    b6sl_03_odBoxOk 5
      ⟨871, 873, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_47 :
    b6sl_03_odBoxOk 5
      ⟨873, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_48 :
    b6sl_03_odBoxOk 5
      ⟨875, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_49 :
    b6sl_03_odBoxOk 5
      ⟨877, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_50 :
    b6sl_03_odBoxOk 5
      ⟨879, 881, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_51 :
    b6sl_03_odBoxOk 5
      ⟨881, 882, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_52 :
    b6sl_03_odBoxOk 5
      ⟨882, 883, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_53 :
    b6sl_03_odBoxOk 5
      ⟨883, 884, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_54 :
    b6sl_03_odBoxOk 5
      ⟨884, 885, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_55 :
    b6sl_03_odBoxOk 5
      ⟨885, 886, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_56 :
    b6sl_03_odBoxOk 5
      ⟨886, 887, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_57 :
    b6sl_03_odBoxOk 5
      ⟨887, 888, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_58 :
    b6sl_03_odBoxOk 5
      ⟨888, 889, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_59 :
    b6sl_03_odBoxOk 5
      ⟨1778, 1779, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_60 :
    b6sl_03_odBoxOk 5
      ⟨1779, 1780, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_61 :
    b6sl_03_odBoxOk 5
      ⟨1780, 1781, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_62 :
    b6sl_03_odBoxOk 5
      ⟨1781, 1782, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_63 :
    b6sl_03_odBoxOk 5
      ⟨1782, 1783, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_64 :
    b6sl_03_odBoxOk 5
      ⟨1783, 1784, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_65 :
    b6sl_03_odBoxOk 5
      ⟨1784, 1785, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_66 :
    b6sl_03_odBoxOk 5
      ⟨1785, 1786, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_67 :
    b6sl_03_odBoxOk 5
      ⟨1786, 1787, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_68 :
    b6sl_03_odBoxOk 5
      ⟨1787, 1788, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_69 :
    b6sl_03_odBoxOk 5
      ⟨1788, 1789, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_70 :
    b6sl_03_odBoxOk 5
      ⟨1789, 1791, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_71 :
    b6sl_03_odBoxOk 5
      ⟨1791, 1793, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_72 :
    b6sl_03_odBoxOk 5
      ⟨1793, 1795, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_73 :
    b6sl_03_odBoxOk 5
      ⟨1795, 1797, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_74 :
    b6sl_03_odBoxOk 5
      ⟨1797, 1799, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_75 :
    b6sl_03_odBoxOk 5
      ⟨1799, 1801, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_76 :
    b6sl_03_odBoxOk 5
      ⟨1801, 1805, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_77 :
    b6sl_03_odBoxOk 5
      ⟨1805, 1809, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_78 :
    b6sl_03_odBoxOk 5
      ⟨1809, 1813, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_79 :
    b6sl_03_odBoxOk 5
      ⟨1813, 1817, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_80 :
    b6sl_03_odBoxOk 5
      ⟨1817, 1821, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_81 :
    b6sl_03_odBoxOk 5
      ⟨1821, 1825, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_82 :
    b6sl_03_odBoxOk 5
      ⟨1825, 1833, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_83 :
    b6sl_03_odBoxOk 5
      ⟨1833, 1841, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_84 :
    b6sl_03_odBoxOk 5
      ⟨1841, 1849, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_85 :
    b6sl_03_odBoxOk 5
      ⟨1849, 1857, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_86 :
    b6sl_03_odBoxOk 5
      ⟨1857, 1865, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_87 :
    b6sl_03_odBoxOk 5
      ⟨1865, 1873, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_88 :
    b6sl_03_odBoxOk 5
      ⟨1873, 1881, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_89 :
    b6sl_03_odBoxOk 5
      ⟨1881, 1889, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_90 :
    b6sl_03_odBoxOk 5
      ⟨1889, 1905, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_91 :
    b6sl_03_odBoxOk 5
      ⟨1905, 1921, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_92 :
    b6sl_03_odBoxOk 5
      ⟨1921, 1937, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_93 :
    b6sl_03_odBoxOk 5
      ⟨1937, 1953, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_94 :
    b6sl_03_odBoxOk 5
      ⟨1953, 1969, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_95 :
    b6sl_03_odBoxOk 5
      ⟨1969, 1985, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_96 :
    b6sl_03_odBoxOk 5
      ⟨1985, 2001, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_97 :
    b6sl_03_odBoxOk 5
      ⟨2001, 2017, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_98 :
    b6sl_03_odBoxOk 5
      ⟨2017, 2049, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_99 :
    b6sl_03_odBoxOk 5
      ⟨2049, 2081, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_100 :
    b6sl_03_odBoxOk 5
      ⟨2081, 2113, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_101 :
    b6sl_03_odBoxOk 5
      ⟨2113, 2145, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_102 :
    b6sl_03_odBoxOk 5
      ⟨2145, 2177, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_103 :
    b6sl_03_odBoxOk 5
      ⟨2177, 2209, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_104 :
    b6sl_03_odBoxOk 5
      ⟨2209, 2241, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_105 :
    b6sl_03_odBoxOk 5
      ⟨2241, 2273, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_106 :
    b6sl_03_odBoxOk 5
      ⟨2273, 2305, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_107 :
    b6sl_03_odBoxOk 5
      ⟨2305, 2337, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_108 :
    b6sl_03_odBoxOk 5
      ⟨2337, 2401, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_109 :
    b6sl_03_odBoxOk 5
      ⟨2401, 2465, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_110 :
    b6sl_03_odBoxOk 5
      ⟨2465, 2529, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_111 :
    b6sl_03_odBoxOk 5
      ⟨2529, 2593, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_112 :
    b6sl_03_odBoxOk 5
      ⟨2593, 2657, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_113 :
    b6sl_03_odBoxOk 5
      ⟨2657, 2721, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_114 :
    b6sl_03_odBoxOk 5
      ⟨2721, 2785, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_115 :
    b6sl_03_odBoxOk 5
      ⟨2785, 2849, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_116 :
    b6sl_03_odBoxOk 5
      ⟨2849, 2913, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_117 :
    b6sl_03_odBoxOk 5
      ⟨2913, 2977, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_118 :
    b6sl_03_odBoxOk 5
      ⟨2977, 3041, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_119 :
    b6sl_03_odBoxOk 5
      ⟨3041, 3105, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_120 :
    b6sl_03_odBoxOk 5
      ⟨3105, 3169, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_121 :
    b6sl_03_odBoxOk 5
      ⟨3169, 3233, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_122 :
    b6sl_03_odBoxOk 5
      ⟨3233, 3297, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_123 :
    b6sl_03_odBoxOk 5
      ⟨3297, 3361, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_124 :
    b6sl_03_odBoxOk 5
      ⟨3361, 3425, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_125 :
    b6sl_03_odBoxOk 5
      ⟨3425, 3553, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_126 :
    b6sl_03_odBoxOk 5
      ⟨3553, 3681, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_127 :
    b6sl_03_odBoxOk 5
      ⟨3681, 3809, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_128 :
    b6sl_03_odBoxOk 5
      ⟨3809, 3937, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_129 :
    b6sl_03_odBoxOk 5
      ⟨3937, 4065, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_130 :
    b6sl_03_odBoxOk 5
      ⟨4065, 4193, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_131 :
    b6sl_03_odBoxOk 5
      ⟨4193, 4321, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_132 :
    b6sl_03_odBoxOk 5
      ⟨4321, 4449, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_133 :
    b6sl_03_odBoxOk 5
      ⟨4449, 4577, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_134 :
    b6sl_03_odBoxOk 5
      ⟨4577, 4705, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_135 :
    b6sl_03_odBoxOk 5
      ⟨4705, 4833, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_136 :
    b6sl_03_odBoxOk 5
      ⟨4833, 4961, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_137 :
    b6sl_03_odBoxOk 5
      ⟨4961, 5089, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_138 :
    b6sl_03_odBoxOk 5
      ⟨5089, 5217, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_139 :
    b6sl_03_odBoxOk 5
      ⟨5217, 5345, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_140 :
    b6sl_03_odBoxOk 5
      ⟨5345, 5601, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_141 :
    b6sl_03_odBoxOk 5
      ⟨5601, 5857, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_142 :
    b6sl_03_odBoxOk 5
      ⟨5857, 6113, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_143 :
    b6sl_03_odBoxOk 5
      ⟨6113, 6369, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_144 :
    b6sl_03_odBoxOk 5
      ⟨6369, 6625, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_145 :
    b6sl_03_odBoxOk 5
      ⟨6625, 6881, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_146 :
    b6sl_03_odBoxOk 5
      ⟨6881, 7137, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_147 :
    b6sl_03_odBoxOk 5
      ⟨7137, 7393, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_148 :
    b6sl_03_odBoxOk 5
      ⟨7393, 7649, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_149 :
    b6sl_03_odBoxOk 5
      ⟨7649, 7905, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_150 :
    b6sl_03_odBoxOk 5
      ⟨7905, 8161, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_151 :
    b6sl_03_odBoxOk 5
      ⟨8161, 8673, 256, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_152 :
    b6sl_03_odBoxOk 5
      ⟨8673, 9185, 256, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_153 :
    b6sl_03_odBoxOk 5
      ⟨9185, 9697, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_154 :
    b6sl_03_odBoxOk 5
      ⟨9697, 10209, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_155 :
    b6sl_03_odBoxOk 5
      ⟨10209, 10721, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_156 :
    b6sl_03_odBoxOk 5
      ⟨10721, 11233, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_157 :
    b6sl_03_odBoxOk 5
      ⟨11233, 11745, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_158 :
    b6sl_03_odBoxOk 5
      ⟨11745, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 5
      48 1
      1779 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 5
      48 1
      6 1 (b6sl_03_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_59 <|
  hr
private theorem b6sl_03_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 5
      48 1
      3105 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 5
      48 1
      1779 256 (b6sl_03_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_119 <|
  hr
private theorem b6sl_03_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 5
      48 1
      3105 256 b6sl_03_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od5_158 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_03_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 5
      48 1
      6 1 b6sl_03_od5_boxes = true :=
  b6sl_03_od5_ok_s0 <|
  b6sl_03_od5_ok_s1 <|
  b6sl_03_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
