/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB06bbCore

/-!
# Mixed Odd Chunk 5 for `[0.5165,0.517]x[1.382656,1.383438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9abb_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_06bb_od5_0 :
    m9abb_06bb_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_1 :
    m9abb_06bb_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_2 :
    m9abb_06bb_odBoxOk 5
      ⟨98, 99, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_3 :
    m9abb_06bb_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_4 :
    m9abb_06bb_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_5 :
    m9abb_06bb_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_6 :
    m9abb_06bb_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_7 :
    m9abb_06bb_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_8 :
    m9abb_06bb_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_9 :
    m9abb_06bb_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_10 :
    m9abb_06bb_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_11 :
    m9abb_06bb_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_12 :
    m9abb_06bb_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_13 :
    m9abb_06bb_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_14 :
    m9abb_06bb_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_15 :
    m9abb_06bb_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_16 :
    m9abb_06bb_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_17 :
    m9abb_06bb_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_18 :
    m9abb_06bb_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_19 :
    m9abb_06bb_odBoxOk 5
      ⟨416, 417, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_20 :
    m9abb_06bb_odBoxOk 5
      ⟨417, 418, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_21 :
    m9abb_06bb_odBoxOk 5
      ⟨418, 419, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_22 :
    m9abb_06bb_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_23 :
    m9abb_06bb_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_24 :
    m9abb_06bb_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_25 :
    m9abb_06bb_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_26 :
    m9abb_06bb_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_27 :
    m9abb_06bb_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_28 :
    m9abb_06bb_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_29 :
    m9abb_06bb_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_30 :
    m9abb_06bb_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_31 :
    m9abb_06bb_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_32 :
    m9abb_06bb_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_33 :
    m9abb_06bb_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_34 :
    m9abb_06bb_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_35 :
    m9abb_06bb_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_36 :
    m9abb_06bb_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_37 :
    m9abb_06bb_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_38 :
    m9abb_06bb_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_39 :
    m9abb_06bb_odBoxOk 5
      ⟨436, 437, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_40 :
    m9abb_06bb_odBoxOk 5
      ⟨437, 438, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_41 :
    m9abb_06bb_odBoxOk 5
      ⟨438, 439, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_42 :
    m9abb_06bb_odBoxOk 5
      ⟨878, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_43 :
    m9abb_06bb_odBoxOk 5
      ⟨879, 880, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_44 :
    m9abb_06bb_odBoxOk 5
      ⟨880, 881, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_45 :
    m9abb_06bb_odBoxOk 5
      ⟨881, 882, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_46 :
    m9abb_06bb_odBoxOk 5
      ⟨882, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_47 :
    m9abb_06bb_odBoxOk 5
      ⟨883, 884, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_48 :
    m9abb_06bb_odBoxOk 5
      ⟨884, 885, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_49 :
    m9abb_06bb_odBoxOk 5
      ⟨885, 886, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_50 :
    m9abb_06bb_odBoxOk 5
      ⟨886, 887, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_51 :
    m9abb_06bb_odBoxOk 5
      ⟨887, 888, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_52 :
    m9abb_06bb_odBoxOk 5
      ⟨1776, 1777, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_53 :
    m9abb_06bb_odBoxOk 5
      ⟨1777, 1778, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_54 :
    m9abb_06bb_odBoxOk 5
      ⟨1778, 1779, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_55 :
    m9abb_06bb_odBoxOk 5
      ⟨1779, 1780, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_56 :
    m9abb_06bb_odBoxOk 5
      ⟨1780, 1781, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_57 :
    m9abb_06bb_odBoxOk 5
      ⟨1781, 1782, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_58 :
    m9abb_06bb_odBoxOk 5
      ⟨1782, 1783, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_59 :
    m9abb_06bb_odBoxOk 5
      ⟨1783, 1784, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_60 :
    m9abb_06bb_odBoxOk 5
      ⟨1784, 1785, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_61 :
    m9abb_06bb_odBoxOk 5
      ⟨1785, 1786, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_62 :
    m9abb_06bb_odBoxOk 5
      ⟨1786, 1787, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_63 :
    m9abb_06bb_odBoxOk 5
      ⟨1787, 1789, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_64 :
    m9abb_06bb_odBoxOk 5
      ⟨1789, 1791, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_65 :
    m9abb_06bb_odBoxOk 5
      ⟨1791, 1793, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_66 :
    m9abb_06bb_odBoxOk 5
      ⟨1793, 1795, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_67 :
    m9abb_06bb_odBoxOk 5
      ⟨1795, 1797, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_68 :
    m9abb_06bb_odBoxOk 5
      ⟨1797, 1799, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_69 :
    m9abb_06bb_odBoxOk 5
      ⟨1799, 1801, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_70 :
    m9abb_06bb_odBoxOk 5
      ⟨1801, 1805, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_71 :
    m9abb_06bb_odBoxOk 5
      ⟨1805, 1809, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_72 :
    m9abb_06bb_odBoxOk 5
      ⟨1809, 1813, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_73 :
    m9abb_06bb_odBoxOk 5
      ⟨1813, 1817, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_74 :
    m9abb_06bb_odBoxOk 5
      ⟨1817, 1821, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_75 :
    m9abb_06bb_odBoxOk 5
      ⟨1821, 1825, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_76 :
    m9abb_06bb_odBoxOk 5
      ⟨1825, 1829, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_77 :
    m9abb_06bb_odBoxOk 5
      ⟨1829, 1837, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_78 :
    m9abb_06bb_odBoxOk 5
      ⟨1837, 1845, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_79 :
    m9abb_06bb_odBoxOk 5
      ⟨1845, 1853, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_80 :
    m9abb_06bb_odBoxOk 5
      ⟨1853, 1861, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_81 :
    m9abb_06bb_odBoxOk 5
      ⟨1861, 1869, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_82 :
    m9abb_06bb_odBoxOk 5
      ⟨1869, 1877, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_83 :
    m9abb_06bb_odBoxOk 5
      ⟨1877, 1885, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_84 :
    m9abb_06bb_odBoxOk 5
      ⟨1885, 1893, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_85 :
    m9abb_06bb_odBoxOk 5
      ⟨1893, 1909, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_86 :
    m9abb_06bb_odBoxOk 5
      ⟨1909, 1925, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_87 :
    m9abb_06bb_odBoxOk 5
      ⟨1925, 1941, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_88 :
    m9abb_06bb_odBoxOk 5
      ⟨1941, 1957, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_89 :
    m9abb_06bb_odBoxOk 5
      ⟨1957, 1973, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_90 :
    m9abb_06bb_odBoxOk 5
      ⟨1973, 1989, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_91 :
    m9abb_06bb_odBoxOk 5
      ⟨1989, 2005, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_92 :
    m9abb_06bb_odBoxOk 5
      ⟨2005, 2021, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_93 :
    m9abb_06bb_odBoxOk 5
      ⟨2021, 2037, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_94 :
    m9abb_06bb_odBoxOk 5
      ⟨2037, 2069, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_95 :
    m9abb_06bb_odBoxOk 5
      ⟨2069, 2101, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_96 :
    m9abb_06bb_odBoxOk 5
      ⟨2101, 2133, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_97 :
    m9abb_06bb_odBoxOk 5
      ⟨2133, 2165, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_98 :
    m9abb_06bb_odBoxOk 5
      ⟨2165, 2197, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_99 :
    m9abb_06bb_odBoxOk 5
      ⟨2197, 2229, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_100 :
    m9abb_06bb_odBoxOk 5
      ⟨2229, 2261, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_101 :
    m9abb_06bb_odBoxOk 5
      ⟨2261, 2293, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_102 :
    m9abb_06bb_odBoxOk 5
      ⟨2293, 2325, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_103 :
    m9abb_06bb_odBoxOk 5
      ⟨2325, 2357, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_104 :
    m9abb_06bb_odBoxOk 5
      ⟨2357, 2389, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_105 :
    m9abb_06bb_odBoxOk 5
      ⟨2389, 2421, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_106 :
    m9abb_06bb_odBoxOk 5
      ⟨2421, 2485, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_107 :
    m9abb_06bb_odBoxOk 5
      ⟨2485, 2549, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_108 :
    m9abb_06bb_odBoxOk 5
      ⟨2549, 2613, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_109 :
    m9abb_06bb_odBoxOk 5
      ⟨2613, 2677, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_110 :
    m9abb_06bb_odBoxOk 5
      ⟨2677, 2741, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_111 :
    m9abb_06bb_odBoxOk 5
      ⟨2741, 2805, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_112 :
    m9abb_06bb_odBoxOk 5
      ⟨2805, 2869, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_113 :
    m9abb_06bb_odBoxOk 5
      ⟨2869, 2933, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_114 :
    m9abb_06bb_odBoxOk 5
      ⟨2933, 2997, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_115 :
    m9abb_06bb_odBoxOk 5
      ⟨2997, 3061, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_116 :
    m9abb_06bb_odBoxOk 5
      ⟨3061, 3125, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_117 :
    m9abb_06bb_odBoxOk 5
      ⟨3125, 3189, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_118 :
    m9abb_06bb_odBoxOk 5
      ⟨3189, 3253, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_119 :
    m9abb_06bb_odBoxOk 5
      ⟨3253, 3317, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_120 :
    m9abb_06bb_odBoxOk 5
      ⟨3317, 3381, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_121 :
    m9abb_06bb_odBoxOk 5
      ⟨3381, 3445, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_122 :
    m9abb_06bb_odBoxOk 5
      ⟨3445, 3509, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_123 :
    m9abb_06bb_odBoxOk 5
      ⟨3509, 3573, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_124 :
    m9abb_06bb_odBoxOk 5
      ⟨3573, 3637, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_125 :
    m9abb_06bb_odBoxOk 5
      ⟨3637, 3765, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_126 :
    m9abb_06bb_odBoxOk 5
      ⟨3765, 3893, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_127 :
    m9abb_06bb_odBoxOk 5
      ⟨3893, 4021, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_128 :
    m9abb_06bb_odBoxOk 5
      ⟨4021, 4149, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_129 :
    m9abb_06bb_odBoxOk 5
      ⟨4149, 4277, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_130 :
    m9abb_06bb_odBoxOk 5
      ⟨4277, 4405, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_131 :
    m9abb_06bb_odBoxOk 5
      ⟨4405, 4533, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_132 :
    m9abb_06bb_odBoxOk 5
      ⟨4533, 4661, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_133 :
    m9abb_06bb_odBoxOk 5
      ⟨4661, 4789, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_134 :
    m9abb_06bb_odBoxOk 5
      ⟨4789, 4917, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_135 :
    m9abb_06bb_odBoxOk 5
      ⟨4917, 5045, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_136 :
    m9abb_06bb_odBoxOk 5
      ⟨5045, 5173, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_137 :
    m9abb_06bb_odBoxOk 5
      ⟨5173, 5301, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_138 :
    m9abb_06bb_odBoxOk 5
      ⟨5301, 5429, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_139 :
    m9abb_06bb_odBoxOk 5
      ⟨5429, 5557, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_140 :
    m9abb_06bb_odBoxOk 5
      ⟨5557, 5685, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_141 :
    m9abb_06bb_odBoxOk 5
      ⟨5685, 5813, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_142 :
    m9abb_06bb_odBoxOk 5
      ⟨5813, 6069, 256, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_143 :
    m9abb_06bb_odBoxOk 5
      ⟨6069, 6325, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_144 :
    m9abb_06bb_odBoxOk 5
      ⟨6325, 6581, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_145 :
    m9abb_06bb_odBoxOk 5
      ⟨6581, 6837, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_146 :
    m9abb_06bb_odBoxOk 5
      ⟨6837, 7093, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_147 :
    m9abb_06bb_odBoxOk 5
      ⟨7093, 7349, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_148 :
    m9abb_06bb_odBoxOk 5
      ⟨7349, 7605, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_149 :
    m9abb_06bb_odBoxOk 5
      ⟨7605, 7861, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_150 :
    m9abb_06bb_odBoxOk 5
      ⟨7861, 8117, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_151 :
    m9abb_06bb_odBoxOk 5
      ⟨8117, 8373, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_152 :
    m9abb_06bb_odBoxOk 5
      ⟨8373, 8629, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_153 :
    m9abb_06bb_odBoxOk 5
      ⟨8629, 8885, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_154 :
    m9abb_06bb_odBoxOk 5
      ⟨8885, 9141, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_155 :
    m9abb_06bb_odBoxOk 5
      ⟨9141, 9653, 256, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_156 :
    m9abb_06bb_odBoxOk 5
      ⟨9653, 10165, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_157 :
    m9abb_06bb_odBoxOk 5
      ⟨10165, 10677, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_158 :
    m9abb_06bb_odBoxOk 5
      ⟨10677, 11189, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_159 :
    m9abb_06bb_odBoxOk 5
      ⟨11189, 11701, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_160 :
    m9abb_06bb_odBoxOk 5
      ⟨11701, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 5
      48 1
      1784 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 5
      48 1
      6 1 (m9abb_06bb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_59 <|
  hr
private theorem m9abb_06bb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 5
      48 1
      3317 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 5
      48 1
      1784 256 (m9abb_06bb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_119 <|
  hr
private theorem m9abb_06bb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 5
      48 1
      3317 256 m9abb_06bb_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od5_160 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_06bb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 5
      48 1
      6 1 m9abb_06bb_od5_boxes = true :=
  m9abb_06bb_od5_ok_s0 <|
  m9abb_06bb_od5_ok_s1 <|
  m9abb_06bb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
