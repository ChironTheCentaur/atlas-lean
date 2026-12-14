/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B07Core

/-!
# Mixed Odd Chunk 5 for `[0.51805,0.5184]x[1.399,1.3992]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r4b_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_07_od5_0 :
    b6r4b_07_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_1 :
    b6r4b_07_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_2 :
    b6r4b_07_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_3 :
    b6r4b_07_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_4 :
    b6r4b_07_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_5 :
    b6r4b_07_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_6 :
    b6r4b_07_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_7 :
    b6r4b_07_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_8 :
    b6r4b_07_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_9 :
    b6r4b_07_odBoxOk 5
      ⟨406, 407, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_10 :
    b6r4b_07_odBoxOk 5
      ⟨407, 408, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_11 :
    b6r4b_07_odBoxOk 5
      ⟨408, 409, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_12 :
    b6r4b_07_odBoxOk 5
      ⟨818, 819, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_13 :
    b6r4b_07_odBoxOk 5
      ⟨819, 820, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_14 :
    b6r4b_07_odBoxOk 5
      ⟨820, 821, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_15 :
    b6r4b_07_odBoxOk 5
      ⟨821, 822, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_16 :
    b6r4b_07_odBoxOk 5
      ⟨822, 823, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_17 :
    b6r4b_07_odBoxOk 5
      ⟨823, 824, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_18 :
    b6r4b_07_odBoxOk 5
      ⟨824, 825, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_19 :
    b6r4b_07_odBoxOk 5
      ⟨825, 826, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_20 :
    b6r4b_07_odBoxOk 5
      ⟨826, 827, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_21 :
    b6r4b_07_odBoxOk 5
      ⟨827, 828, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_22 :
    b6r4b_07_odBoxOk 5
      ⟨414, 415, 64, 42, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_23 :
    b6r4b_07_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_24 :
    b6r4b_07_odBoxOk 5
      ⟨832, 833, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_25 :
    b6r4b_07_odBoxOk 5
      ⟨833, 834, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_26 :
    b6r4b_07_odBoxOk 5
      ⟨834, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_27 :
    b6r4b_07_odBoxOk 5
      ⟨835, 837, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_28 :
    b6r4b_07_odBoxOk 5
      ⟨837, 839, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_29 :
    b6r4b_07_odBoxOk 5
      ⟨839, 841, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_30 :
    b6r4b_07_odBoxOk 5
      ⟨841, 843, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_31 :
    b6r4b_07_odBoxOk 5
      ⟨843, 845, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_32 :
    b6r4b_07_odBoxOk 5
      ⟨845, 847, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_33 :
    b6r4b_07_odBoxOk 5
      ⟨847, 849, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_34 :
    b6r4b_07_odBoxOk 5
      ⟨849, 851, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_35 :
    b6r4b_07_odBoxOk 5
      ⟨851, 853, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_36 :
    b6r4b_07_odBoxOk 5
      ⟨853, 855, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_37 :
    b6r4b_07_odBoxOk 5
      ⟨855, 857, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_38 :
    b6r4b_07_odBoxOk 5
      ⟨857, 859, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_39 :
    b6r4b_07_odBoxOk 5
      ⟨859, 861, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_40 :
    b6r4b_07_odBoxOk 5
      ⟨861, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_41 :
    b6r4b_07_odBoxOk 5
      ⟨863, 865, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_42 :
    b6r4b_07_odBoxOk 5
      ⟨865, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_43 :
    b6r4b_07_odBoxOk 5
      ⟨867, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_44 :
    b6r4b_07_odBoxOk 5
      ⟨869, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_45 :
    b6r4b_07_odBoxOk 5
      ⟨871, 873, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_46 :
    b6r4b_07_odBoxOk 5
      ⟨873, 875, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_47 :
    b6r4b_07_odBoxOk 5
      ⟨875, 877, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_48 :
    b6r4b_07_odBoxOk 5
      ⟨877, 878, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_49 :
    b6r4b_07_odBoxOk 5
      ⟨878, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_50 :
    b6r4b_07_odBoxOk 5
      ⟨879, 880, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_51 :
    b6r4b_07_odBoxOk 5
      ⟨880, 881, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_52 :
    b6r4b_07_odBoxOk 5
      ⟨881, 882, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_53 :
    b6r4b_07_odBoxOk 5
      ⟨882, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_54 :
    b6r4b_07_odBoxOk 5
      ⟨883, 884, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_55 :
    b6r4b_07_odBoxOk 5
      ⟨884, 885, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_56 :
    b6r4b_07_odBoxOk 5
      ⟨885, 886, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_57 :
    b6r4b_07_odBoxOk 5
      ⟨886, 887, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_58 :
    b6r4b_07_odBoxOk 5
      ⟨887, 888, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_59 :
    b6r4b_07_odBoxOk 5
      ⟨1776, 1777, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_60 :
    b6r4b_07_odBoxOk 5
      ⟨1777, 1778, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_61 :
    b6r4b_07_odBoxOk 5
      ⟨1778, 1779, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_62 :
    b6r4b_07_odBoxOk 5
      ⟨1779, 1780, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_63 :
    b6r4b_07_odBoxOk 5
      ⟨1780, 1781, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_64 :
    b6r4b_07_odBoxOk 5
      ⟨1781, 1783, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_65 :
    b6r4b_07_odBoxOk 5
      ⟨1783, 1785, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_66 :
    b6r4b_07_odBoxOk 5
      ⟨1785, 1787, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_67 :
    b6r4b_07_odBoxOk 5
      ⟨1787, 1789, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_68 :
    b6r4b_07_odBoxOk 5
      ⟨1789, 1791, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_69 :
    b6r4b_07_odBoxOk 5
      ⟨1791, 1793, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_70 :
    b6r4b_07_odBoxOk 5
      ⟨1793, 1795, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_71 :
    b6r4b_07_odBoxOk 5
      ⟨1795, 1799, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_72 :
    b6r4b_07_odBoxOk 5
      ⟨1799, 1803, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_73 :
    b6r4b_07_odBoxOk 5
      ⟨1803, 1807, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_74 :
    b6r4b_07_odBoxOk 5
      ⟨1807, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_75 :
    b6r4b_07_odBoxOk 5
      ⟨1811, 1815, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_76 :
    b6r4b_07_odBoxOk 5
      ⟨1815, 1819, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_77 :
    b6r4b_07_odBoxOk 5
      ⟨1819, 1823, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_78 :
    b6r4b_07_odBoxOk 5
      ⟨1823, 1831, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_79 :
    b6r4b_07_odBoxOk 5
      ⟨1831, 1839, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_80 :
    b6r4b_07_odBoxOk 5
      ⟨1839, 1847, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_81 :
    b6r4b_07_odBoxOk 5
      ⟨1847, 1855, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_82 :
    b6r4b_07_odBoxOk 5
      ⟨1855, 1863, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_83 :
    b6r4b_07_odBoxOk 5
      ⟨1863, 1871, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_84 :
    b6r4b_07_odBoxOk 5
      ⟨1871, 1879, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_85 :
    b6r4b_07_odBoxOk 5
      ⟨1879, 1895, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_86 :
    b6r4b_07_odBoxOk 5
      ⟨1895, 1911, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_87 :
    b6r4b_07_odBoxOk 5
      ⟨1911, 1927, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_88 :
    b6r4b_07_odBoxOk 5
      ⟨1927, 1943, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_89 :
    b6r4b_07_odBoxOk 5
      ⟨1943, 1959, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_90 :
    b6r4b_07_odBoxOk 5
      ⟨1959, 1975, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_91 :
    b6r4b_07_odBoxOk 5
      ⟨1975, 1991, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_92 :
    b6r4b_07_odBoxOk 5
      ⟨1991, 2007, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_93 :
    b6r4b_07_odBoxOk 5
      ⟨2007, 2039, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_94 :
    b6r4b_07_odBoxOk 5
      ⟨2039, 2071, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_95 :
    b6r4b_07_odBoxOk 5
      ⟨2071, 2103, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_96 :
    b6r4b_07_odBoxOk 5
      ⟨2103, 2135, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_97 :
    b6r4b_07_odBoxOk 5
      ⟨2135, 2167, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_98 :
    b6r4b_07_odBoxOk 5
      ⟨2167, 2199, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_99 :
    b6r4b_07_odBoxOk 5
      ⟨2199, 2231, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_100 :
    b6r4b_07_odBoxOk 5
      ⟨2231, 2263, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_101 :
    b6r4b_07_odBoxOk 5
      ⟨2263, 2295, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_102 :
    b6r4b_07_odBoxOk 5
      ⟨2295, 2327, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_103 :
    b6r4b_07_odBoxOk 5
      ⟨2327, 2391, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_104 :
    b6r4b_07_odBoxOk 5
      ⟨2391, 2455, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_105 :
    b6r4b_07_odBoxOk 5
      ⟨2455, 2519, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_106 :
    b6r4b_07_odBoxOk 5
      ⟨2519, 2583, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_107 :
    b6r4b_07_odBoxOk 5
      ⟨2583, 2647, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_108 :
    b6r4b_07_odBoxOk 5
      ⟨2647, 2711, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_109 :
    b6r4b_07_odBoxOk 5
      ⟨2711, 2775, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_110 :
    b6r4b_07_odBoxOk 5
      ⟨2775, 2839, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_111 :
    b6r4b_07_odBoxOk 5
      ⟨2839, 2903, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_112 :
    b6r4b_07_odBoxOk 5
      ⟨2903, 2967, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_113 :
    b6r4b_07_odBoxOk 5
      ⟨2967, 3031, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_114 :
    b6r4b_07_odBoxOk 5
      ⟨3031, 3095, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_115 :
    b6r4b_07_odBoxOk 5
      ⟨3095, 3159, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_116 :
    b6r4b_07_odBoxOk 5
      ⟨3159, 3287, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_117 :
    b6r4b_07_odBoxOk 5
      ⟨3287, 3415, 256, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_118 :
    b6r4b_07_odBoxOk 5
      ⟨3415, 3543, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_119 :
    b6r4b_07_odBoxOk 5
      ⟨3543, 3671, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_120 :
    b6r4b_07_odBoxOk 5
      ⟨3671, 3799, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_121 :
    b6r4b_07_odBoxOk 5
      ⟨3799, 3927, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_122 :
    b6r4b_07_odBoxOk 5
      ⟨3927, 4055, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_123 :
    b6r4b_07_odBoxOk 5
      ⟨4055, 4183, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_124 :
    b6r4b_07_odBoxOk 5
      ⟨4183, 4311, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_125 :
    b6r4b_07_odBoxOk 5
      ⟨4311, 4439, 256, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_126 :
    b6r4b_07_odBoxOk 5
      ⟨4439, 4567, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_127 :
    b6r4b_07_odBoxOk 5
      ⟨4567, 4695, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_128 :
    b6r4b_07_odBoxOk 5
      ⟨4695, 4823, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_129 :
    b6r4b_07_odBoxOk 5
      ⟨4823, 4951, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_130 :
    b6r4b_07_odBoxOk 5
      ⟨4951, 5079, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_131 :
    b6r4b_07_odBoxOk 5
      ⟨5079, 5335, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_132 :
    b6r4b_07_odBoxOk 5
      ⟨5335, 5591, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_133 :
    b6r4b_07_odBoxOk 5
      ⟨5591, 5847, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_134 :
    b6r4b_07_odBoxOk 5
      ⟨5847, 6103, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_135 :
    b6r4b_07_odBoxOk 5
      ⟨6103, 6359, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_136 :
    b6r4b_07_odBoxOk 5
      ⟨6359, 6615, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_137 :
    b6r4b_07_odBoxOk 5
      ⟨6615, 6871, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_138 :
    b6r4b_07_odBoxOk 5
      ⟨6871, 7127, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_139 :
    b6r4b_07_odBoxOk 5
      ⟨7127, 7383, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_140 :
    b6r4b_07_odBoxOk 5
      ⟨7383, 7639, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_141 :
    b6r4b_07_odBoxOk 5
      ⟨7639, 7895, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_142 :
    b6r4b_07_odBoxOk 5
      ⟨7895, 8407, 256, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_143 :
    b6r4b_07_odBoxOk 5
      ⟨8407, 8919, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_144 :
    b6r4b_07_odBoxOk 5
      ⟨8919, 9431, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_145 :
    b6r4b_07_odBoxOk 5
      ⟨9431, 9943, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_146 :
    b6r4b_07_odBoxOk 5
      ⟨9943, 10455, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_147 :
    b6r4b_07_odBoxOk 5
      ⟨10455, 10967, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_148 :
    b6r4b_07_odBoxOk 5
      ⟨10967, 11479, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_149 :
    b6r4b_07_odBoxOk 5
      ⟨11479, 12288, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 5
      48 1
      1777 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 5
      48 1
      6 1 (b6r4b_07_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_59 <|
  hr
private theorem b6r4b_07_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 5
      48 1
      3671 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 5
      48 1
      1777 256 (b6r4b_07_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_119 <|
  hr
private theorem b6r4b_07_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 5
      48 1
      3671 256 b6r4b_07_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od5_149 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4b_07_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 5
      48 1
      6 1 b6r4b_07_od5_boxes = true :=
  b6r4b_07_od5_ok_s0 <|
  b6r4b_07_od5_ok_s1 <|
  b6r4b_07_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
