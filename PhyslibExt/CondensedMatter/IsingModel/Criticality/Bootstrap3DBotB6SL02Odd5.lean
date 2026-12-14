/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL02Core

/-!
# Mixed Odd Chunk 5 for `[0.51805,0.5184]x[1.3965,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6sl_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_02_od5_0 :
    b6sl_02_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_1 :
    b6sl_02_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_2 :
    b6sl_02_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_3 :
    b6sl_02_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_4 :
    b6sl_02_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_5 :
    b6sl_02_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_6 :
    b6sl_02_odBoxOk 5
      ⟨400, 401, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_7 :
    b6sl_02_odBoxOk 5
      ⟨401, 402, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_8 :
    b6sl_02_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_9 :
    b6sl_02_odBoxOk 5
      ⟨403, 404, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_10 :
    b6sl_02_odBoxOk 5
      ⟨404, 405, 64, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_11 :
    b6sl_02_odBoxOk 5
      ⟨810, 811, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_12 :
    b6sl_02_odBoxOk 5
      ⟨811, 812, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_13 :
    b6sl_02_odBoxOk 5
      ⟨812, 813, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_14 :
    b6sl_02_odBoxOk 5
      ⟨813, 814, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_15 :
    b6sl_02_odBoxOk 5
      ⟨814, 815, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_16 :
    b6sl_02_odBoxOk 5
      ⟨815, 816, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_17 :
    b6sl_02_odBoxOk 5
      ⟨816, 817, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_18 :
    b6sl_02_odBoxOk 5
      ⟨817, 818, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_19 :
    b6sl_02_odBoxOk 5
      ⟨818, 819, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_20 :
    b6sl_02_odBoxOk 5
      ⟨819, 821, 128, 42, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_21 :
    b6sl_02_odBoxOk 5
      ⟨821, 823, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_22 :
    b6sl_02_odBoxOk 5
      ⟨823, 825, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_23 :
    b6sl_02_odBoxOk 5
      ⟨825, 827, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_24 :
    b6sl_02_odBoxOk 5
      ⟨827, 829, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_25 :
    b6sl_02_odBoxOk 5
      ⟨829, 831, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_26 :
    b6sl_02_odBoxOk 5
      ⟨831, 833, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_27 :
    b6sl_02_odBoxOk 5
      ⟨833, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_28 :
    b6sl_02_odBoxOk 5
      ⟨835, 837, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_29 :
    b6sl_02_odBoxOk 5
      ⟨837, 839, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_30 :
    b6sl_02_odBoxOk 5
      ⟨839, 841, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_31 :
    b6sl_02_odBoxOk 5
      ⟨841, 843, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_32 :
    b6sl_02_odBoxOk 5
      ⟨843, 845, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_33 :
    b6sl_02_odBoxOk 5
      ⟨845, 847, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_34 :
    b6sl_02_odBoxOk 5
      ⟨847, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_35 :
    b6sl_02_odBoxOk 5
      ⟨849, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_36 :
    b6sl_02_odBoxOk 5
      ⟨851, 853, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_37 :
    b6sl_02_odBoxOk 5
      ⟨853, 855, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_38 :
    b6sl_02_odBoxOk 5
      ⟨855, 857, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_39 :
    b6sl_02_odBoxOk 5
      ⟨857, 859, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_40 :
    b6sl_02_odBoxOk 5
      ⟨859, 861, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_41 :
    b6sl_02_odBoxOk 5
      ⟨861, 863, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_42 :
    b6sl_02_odBoxOk 5
      ⟨863, 865, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_43 :
    b6sl_02_odBoxOk 5
      ⟨865, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_44 :
    b6sl_02_odBoxOk 5
      ⟨867, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_45 :
    b6sl_02_odBoxOk 5
      ⟨869, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_46 :
    b6sl_02_odBoxOk 5
      ⟨871, 873, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_47 :
    b6sl_02_odBoxOk 5
      ⟨873, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_48 :
    b6sl_02_odBoxOk 5
      ⟨875, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_49 :
    b6sl_02_odBoxOk 5
      ⟨877, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_50 :
    b6sl_02_odBoxOk 5
      ⟨879, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_51 :
    b6sl_02_odBoxOk 5
      ⟨881, 882, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_52 :
    b6sl_02_odBoxOk 5
      ⟨882, 883, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_53 :
    b6sl_02_odBoxOk 5
      ⟨883, 884, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_54 :
    b6sl_02_odBoxOk 5
      ⟨884, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_55 :
    b6sl_02_odBoxOk 5
      ⟨885, 886, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_56 :
    b6sl_02_odBoxOk 5
      ⟨886, 887, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_57 :
    b6sl_02_odBoxOk 5
      ⟨887, 888, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_58 :
    b6sl_02_odBoxOk 5
      ⟨888, 889, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_59 :
    b6sl_02_odBoxOk 5
      ⟨889, 890, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_60 :
    b6sl_02_odBoxOk 5
      ⟨1780, 1781, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_61 :
    b6sl_02_odBoxOk 5
      ⟨1781, 1782, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_62 :
    b6sl_02_odBoxOk 5
      ⟨1782, 1783, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_63 :
    b6sl_02_odBoxOk 5
      ⟨1783, 1784, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_64 :
    b6sl_02_odBoxOk 5
      ⟨1784, 1785, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_65 :
    b6sl_02_odBoxOk 5
      ⟨1785, 1786, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_66 :
    b6sl_02_odBoxOk 5
      ⟨1786, 1787, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_67 :
    b6sl_02_odBoxOk 5
      ⟨1787, 1789, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_68 :
    b6sl_02_odBoxOk 5
      ⟨1789, 1791, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_69 :
    b6sl_02_odBoxOk 5
      ⟨1791, 1793, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_70 :
    b6sl_02_odBoxOk 5
      ⟨1793, 1795, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_71 :
    b6sl_02_odBoxOk 5
      ⟨1795, 1797, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_72 :
    b6sl_02_odBoxOk 5
      ⟨1797, 1799, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_73 :
    b6sl_02_odBoxOk 5
      ⟨1799, 1803, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_74 :
    b6sl_02_odBoxOk 5
      ⟨1803, 1807, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_75 :
    b6sl_02_odBoxOk 5
      ⟨1807, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_76 :
    b6sl_02_odBoxOk 5
      ⟨1811, 1815, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_77 :
    b6sl_02_odBoxOk 5
      ⟨1815, 1819, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_78 :
    b6sl_02_odBoxOk 5
      ⟨1819, 1823, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_79 :
    b6sl_02_odBoxOk 5
      ⟨1823, 1827, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_80 :
    b6sl_02_odBoxOk 5
      ⟨1827, 1835, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_81 :
    b6sl_02_odBoxOk 5
      ⟨1835, 1843, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_82 :
    b6sl_02_odBoxOk 5
      ⟨1843, 1851, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_83 :
    b6sl_02_odBoxOk 5
      ⟨1851, 1859, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_84 :
    b6sl_02_odBoxOk 5
      ⟨1859, 1867, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_85 :
    b6sl_02_odBoxOk 5
      ⟨1867, 1875, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_86 :
    b6sl_02_odBoxOk 5
      ⟨1875, 1883, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_87 :
    b6sl_02_odBoxOk 5
      ⟨1883, 1899, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_88 :
    b6sl_02_odBoxOk 5
      ⟨1899, 1915, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_89 :
    b6sl_02_odBoxOk 5
      ⟨1915, 1931, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_90 :
    b6sl_02_odBoxOk 5
      ⟨1931, 1947, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_91 :
    b6sl_02_odBoxOk 5
      ⟨1947, 1963, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_92 :
    b6sl_02_odBoxOk 5
      ⟨1963, 1979, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_93 :
    b6sl_02_odBoxOk 5
      ⟨1979, 1995, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_94 :
    b6sl_02_odBoxOk 5
      ⟨1995, 2011, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_95 :
    b6sl_02_odBoxOk 5
      ⟨2011, 2043, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_96 :
    b6sl_02_odBoxOk 5
      ⟨2043, 2075, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_97 :
    b6sl_02_odBoxOk 5
      ⟨2075, 2107, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_98 :
    b6sl_02_odBoxOk 5
      ⟨2107, 2139, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_99 :
    b6sl_02_odBoxOk 5
      ⟨2139, 2171, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_100 :
    b6sl_02_odBoxOk 5
      ⟨2171, 2203, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_101 :
    b6sl_02_odBoxOk 5
      ⟨2203, 2235, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_102 :
    b6sl_02_odBoxOk 5
      ⟨2235, 2267, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_103 :
    b6sl_02_odBoxOk 5
      ⟨2267, 2299, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_104 :
    b6sl_02_odBoxOk 5
      ⟨2299, 2331, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_105 :
    b6sl_02_odBoxOk 5
      ⟨2331, 2363, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_106 :
    b6sl_02_odBoxOk 5
      ⟨2363, 2427, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_107 :
    b6sl_02_odBoxOk 5
      ⟨2427, 2491, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_108 :
    b6sl_02_odBoxOk 5
      ⟨2491, 2555, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_109 :
    b6sl_02_odBoxOk 5
      ⟨2555, 2619, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_110 :
    b6sl_02_odBoxOk 5
      ⟨2619, 2683, 256, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_111 :
    b6sl_02_odBoxOk 5
      ⟨2683, 2747, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_112 :
    b6sl_02_odBoxOk 5
      ⟨2747, 2811, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_113 :
    b6sl_02_odBoxOk 5
      ⟨2811, 2875, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_114 :
    b6sl_02_odBoxOk 5
      ⟨2875, 2939, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_115 :
    b6sl_02_odBoxOk 5
      ⟨2939, 3003, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_116 :
    b6sl_02_odBoxOk 5
      ⟨3003, 3067, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_117 :
    b6sl_02_odBoxOk 5
      ⟨3067, 3131, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_118 :
    b6sl_02_odBoxOk 5
      ⟨3131, 3195, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_119 :
    b6sl_02_odBoxOk 5
      ⟨3195, 3259, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_120 :
    b6sl_02_odBoxOk 5
      ⟨3259, 3323, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_121 :
    b6sl_02_odBoxOk 5
      ⟨3323, 3387, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_122 :
    b6sl_02_odBoxOk 5
      ⟨3387, 3515, 256, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_123 :
    b6sl_02_odBoxOk 5
      ⟨3515, 3643, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_124 :
    b6sl_02_odBoxOk 5
      ⟨3643, 3771, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_125 :
    b6sl_02_odBoxOk 5
      ⟨3771, 3899, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_126 :
    b6sl_02_odBoxOk 5
      ⟨3899, 4027, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_127 :
    b6sl_02_odBoxOk 5
      ⟨4027, 4155, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_128 :
    b6sl_02_odBoxOk 5
      ⟨4155, 4283, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_129 :
    b6sl_02_odBoxOk 5
      ⟨4283, 4411, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_130 :
    b6sl_02_odBoxOk 5
      ⟨4411, 4539, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_131 :
    b6sl_02_odBoxOk 5
      ⟨4539, 4667, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_132 :
    b6sl_02_odBoxOk 5
      ⟨4667, 4795, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_133 :
    b6sl_02_odBoxOk 5
      ⟨4795, 4923, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_134 :
    b6sl_02_odBoxOk 5
      ⟨4923, 5051, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_135 :
    b6sl_02_odBoxOk 5
      ⟨5051, 5179, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_136 :
    b6sl_02_odBoxOk 5
      ⟨5179, 5307, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_137 :
    b6sl_02_odBoxOk 5
      ⟨5307, 5563, 256, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_138 :
    b6sl_02_odBoxOk 5
      ⟨5563, 5819, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_139 :
    b6sl_02_odBoxOk 5
      ⟨5819, 6075, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_140 :
    b6sl_02_odBoxOk 5
      ⟨6075, 6331, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_141 :
    b6sl_02_odBoxOk 5
      ⟨6331, 6587, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_142 :
    b6sl_02_odBoxOk 5
      ⟨6587, 6843, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_143 :
    b6sl_02_odBoxOk 5
      ⟨6843, 7099, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_144 :
    b6sl_02_odBoxOk 5
      ⟨7099, 7355, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_145 :
    b6sl_02_odBoxOk 5
      ⟨7355, 7611, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_146 :
    b6sl_02_odBoxOk 5
      ⟨7611, 7867, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_147 :
    b6sl_02_odBoxOk 5
      ⟨7867, 8123, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_148 :
    b6sl_02_odBoxOk 5
      ⟨8123, 8635, 256, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_149 :
    b6sl_02_odBoxOk 5
      ⟨8635, 9147, 256, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_150 :
    b6sl_02_odBoxOk 5
      ⟨9147, 9659, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_151 :
    b6sl_02_odBoxOk 5
      ⟨9659, 10171, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_152 :
    b6sl_02_odBoxOk 5
      ⟨10171, 10683, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_153 :
    b6sl_02_odBoxOk 5
      ⟨10683, 11195, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_154 :
    b6sl_02_odBoxOk 5
      ⟨11195, 11707, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_155 :
    b6sl_02_odBoxOk 5
      ⟨11707, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 5
      48 1
      890 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 5
      48 1
      6 1 (b6sl_02_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_59 <|
  hr
private theorem b6sl_02_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 5
      48 1
      3259 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 5
      48 1
      890 128 (b6sl_02_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_119 <|
  hr
private theorem b6sl_02_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 5
      48 1
      3259 256 b6sl_02_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od5_155 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_02_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 5
      48 1
      6 1 b6sl_02_od5_boxes = true :=
  b6sl_02_od5_ok_s0 <|
  b6sl_02_od5_ok_s1 <|
  b6sl_02_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
