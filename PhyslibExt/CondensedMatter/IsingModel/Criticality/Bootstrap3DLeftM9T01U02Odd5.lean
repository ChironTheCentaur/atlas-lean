/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U02Core

/-!
# Mixed Odd Chunk 5 for `[0.516,0.517]x[1.385,1.3855]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t01u_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01u_02_od5_0 :
    m9t01u_02_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_1 :
    m9t01u_02_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_2 :
    m9t01u_02_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_3 :
    m9t01u_02_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_4 :
    m9t01u_02_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_5 :
    m9t01u_02_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_6 :
    m9t01u_02_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_7 :
    m9t01u_02_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_8 :
    m9t01u_02_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_9 :
    m9t01u_02_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_10 :
    m9t01u_02_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_11 :
    m9t01u_02_odBoxOk 5
      ⟨408, 409, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_12 :
    m9t01u_02_odBoxOk 5
      ⟨409, 410, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_13 :
    m9t01u_02_odBoxOk 5
      ⟨410, 411, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_14 :
    m9t01u_02_odBoxOk 5
      ⟨411, 412, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_15 :
    m9t01u_02_odBoxOk 5
      ⟨412, 413, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_16 :
    m9t01u_02_odBoxOk 5
      ⟨413, 414, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_17 :
    m9t01u_02_odBoxOk 5
      ⟨414, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_18 :
    m9t01u_02_odBoxOk 5
      ⟨415, 416, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_19 :
    m9t01u_02_odBoxOk 5
      ⟨832, 833, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_20 :
    m9t01u_02_odBoxOk 5
      ⟨833, 834, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_21 :
    m9t01u_02_odBoxOk 5
      ⟨417, 418, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_22 :
    m9t01u_02_odBoxOk 5
      ⟨418, 419, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_23 :
    m9t01u_02_odBoxOk 5
      ⟨419, 420, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_24 :
    m9t01u_02_odBoxOk 5
      ⟨420, 421, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_25 :
    m9t01u_02_odBoxOk 5
      ⟨421, 422, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_26 :
    m9t01u_02_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_27 :
    m9t01u_02_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_28 :
    m9t01u_02_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_29 :
    m9t01u_02_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_30 :
    m9t01u_02_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_31 :
    m9t01u_02_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_32 :
    m9t01u_02_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_33 :
    m9t01u_02_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_34 :
    m9t01u_02_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_35 :
    m9t01u_02_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_36 :
    m9t01u_02_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_37 :
    m9t01u_02_odBoxOk 5
      ⟨433, 434, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_38 :
    m9t01u_02_odBoxOk 5
      ⟨434, 435, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_39 :
    m9t01u_02_odBoxOk 5
      ⟨435, 436, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_40 :
    m9t01u_02_odBoxOk 5
      ⟨436, 437, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_41 :
    m9t01u_02_odBoxOk 5
      ⟨437, 438, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_42 :
    m9t01u_02_odBoxOk 5
      ⟨876, 877, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_43 :
    m9t01u_02_odBoxOk 5
      ⟨877, 878, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_44 :
    m9t01u_02_odBoxOk 5
      ⟨878, 879, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_45 :
    m9t01u_02_odBoxOk 5
      ⟨879, 880, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_46 :
    m9t01u_02_odBoxOk 5
      ⟨880, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_47 :
    m9t01u_02_odBoxOk 5
      ⟨881, 882, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_48 :
    m9t01u_02_odBoxOk 5
      ⟨882, 883, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_49 :
    m9t01u_02_odBoxOk 5
      ⟨883, 884, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_50 :
    m9t01u_02_odBoxOk 5
      ⟨884, 885, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_51 :
    m9t01u_02_odBoxOk 5
      ⟨1770, 1771, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_52 :
    m9t01u_02_odBoxOk 5
      ⟨1771, 1772, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_53 :
    m9t01u_02_odBoxOk 5
      ⟨1772, 1773, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_54 :
    m9t01u_02_odBoxOk 5
      ⟨1773, 1774, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_55 :
    m9t01u_02_odBoxOk 5
      ⟨1774, 1775, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_56 :
    m9t01u_02_odBoxOk 5
      ⟨1775, 1776, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_57 :
    m9t01u_02_odBoxOk 5
      ⟨1776, 1777, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_58 :
    m9t01u_02_odBoxOk 5
      ⟨1777, 1778, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_59 :
    m9t01u_02_odBoxOk 5
      ⟨1778, 1779, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_60 :
    m9t01u_02_odBoxOk 5
      ⟨1779, 1780, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_61 :
    m9t01u_02_odBoxOk 5
      ⟨1780, 1781, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_62 :
    m9t01u_02_odBoxOk 5
      ⟨1781, 1782, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_63 :
    m9t01u_02_odBoxOk 5
      ⟨1782, 1783, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_64 :
    m9t01u_02_odBoxOk 5
      ⟨1783, 1785, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_65 :
    m9t01u_02_odBoxOk 5
      ⟨1785, 1787, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_66 :
    m9t01u_02_odBoxOk 5
      ⟨1787, 1789, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_67 :
    m9t01u_02_odBoxOk 5
      ⟨1789, 1791, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_68 :
    m9t01u_02_odBoxOk 5
      ⟨1791, 1793, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_69 :
    m9t01u_02_odBoxOk 5
      ⟨1793, 1795, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_70 :
    m9t01u_02_odBoxOk 5
      ⟨1795, 1799, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_71 :
    m9t01u_02_odBoxOk 5
      ⟨1799, 1803, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_72 :
    m9t01u_02_odBoxOk 5
      ⟨1803, 1807, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_73 :
    m9t01u_02_odBoxOk 5
      ⟨1807, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_74 :
    m9t01u_02_odBoxOk 5
      ⟨1811, 1815, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_75 :
    m9t01u_02_odBoxOk 5
      ⟨1815, 1819, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_76 :
    m9t01u_02_odBoxOk 5
      ⟨1819, 1823, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_77 :
    m9t01u_02_odBoxOk 5
      ⟨1823, 1831, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_78 :
    m9t01u_02_odBoxOk 5
      ⟨1831, 1839, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_79 :
    m9t01u_02_odBoxOk 5
      ⟨1839, 1847, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_80 :
    m9t01u_02_odBoxOk 5
      ⟨1847, 1855, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_81 :
    m9t01u_02_odBoxOk 5
      ⟨1855, 1863, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_82 :
    m9t01u_02_odBoxOk 5
      ⟨1863, 1871, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_83 :
    m9t01u_02_odBoxOk 5
      ⟨1871, 1879, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_84 :
    m9t01u_02_odBoxOk 5
      ⟨1879, 1887, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_85 :
    m9t01u_02_odBoxOk 5
      ⟨1887, 1903, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_86 :
    m9t01u_02_odBoxOk 5
      ⟨1903, 1919, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_87 :
    m9t01u_02_odBoxOk 5
      ⟨1919, 1935, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_88 :
    m9t01u_02_odBoxOk 5
      ⟨1935, 1951, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_89 :
    m9t01u_02_odBoxOk 5
      ⟨1951, 1967, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_90 :
    m9t01u_02_odBoxOk 5
      ⟨1967, 1983, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_91 :
    m9t01u_02_odBoxOk 5
      ⟨1983, 1999, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_92 :
    m9t01u_02_odBoxOk 5
      ⟨1999, 2015, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_93 :
    m9t01u_02_odBoxOk 5
      ⟨2015, 2031, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_94 :
    m9t01u_02_odBoxOk 5
      ⟨2031, 2063, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_95 :
    m9t01u_02_odBoxOk 5
      ⟨2063, 2095, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_96 :
    m9t01u_02_odBoxOk 5
      ⟨2095, 2127, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_97 :
    m9t01u_02_odBoxOk 5
      ⟨2127, 2159, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_98 :
    m9t01u_02_odBoxOk 5
      ⟨2159, 2191, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_99 :
    m9t01u_02_odBoxOk 5
      ⟨2191, 2223, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_100 :
    m9t01u_02_odBoxOk 5
      ⟨2223, 2255, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_101 :
    m9t01u_02_odBoxOk 5
      ⟨2255, 2287, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_102 :
    m9t01u_02_odBoxOk 5
      ⟨2287, 2319, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_103 :
    m9t01u_02_odBoxOk 5
      ⟨2319, 2351, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_104 :
    m9t01u_02_odBoxOk 5
      ⟨2351, 2415, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_105 :
    m9t01u_02_odBoxOk 5
      ⟨2415, 2479, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_106 :
    m9t01u_02_odBoxOk 5
      ⟨2479, 2543, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_107 :
    m9t01u_02_odBoxOk 5
      ⟨2543, 2607, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_108 :
    m9t01u_02_odBoxOk 5
      ⟨2607, 2671, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_109 :
    m9t01u_02_odBoxOk 5
      ⟨2671, 2735, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_110 :
    m9t01u_02_odBoxOk 5
      ⟨2735, 2799, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_111 :
    m9t01u_02_odBoxOk 5
      ⟨2799, 2863, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_112 :
    m9t01u_02_odBoxOk 5
      ⟨2863, 2927, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_113 :
    m9t01u_02_odBoxOk 5
      ⟨2927, 2991, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_114 :
    m9t01u_02_odBoxOk 5
      ⟨2991, 3055, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_115 :
    m9t01u_02_odBoxOk 5
      ⟨3055, 3119, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_116 :
    m9t01u_02_odBoxOk 5
      ⟨3119, 3183, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_117 :
    m9t01u_02_odBoxOk 5
      ⟨3183, 3247, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_118 :
    m9t01u_02_odBoxOk 5
      ⟨3247, 3311, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_119 :
    m9t01u_02_odBoxOk 5
      ⟨3311, 3375, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_120 :
    m9t01u_02_odBoxOk 5
      ⟨3375, 3439, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_121 :
    m9t01u_02_odBoxOk 5
      ⟨3439, 3567, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_122 :
    m9t01u_02_odBoxOk 5
      ⟨3567, 3695, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_123 :
    m9t01u_02_odBoxOk 5
      ⟨3695, 3823, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_124 :
    m9t01u_02_odBoxOk 5
      ⟨3823, 3951, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_125 :
    m9t01u_02_odBoxOk 5
      ⟨3951, 4079, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_126 :
    m9t01u_02_odBoxOk 5
      ⟨4079, 4207, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_127 :
    m9t01u_02_odBoxOk 5
      ⟨4207, 4335, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_128 :
    m9t01u_02_odBoxOk 5
      ⟨4335, 4463, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_129 :
    m9t01u_02_odBoxOk 5
      ⟨4463, 4591, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_130 :
    m9t01u_02_odBoxOk 5
      ⟨4591, 4719, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_131 :
    m9t01u_02_odBoxOk 5
      ⟨4719, 4847, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_132 :
    m9t01u_02_odBoxOk 5
      ⟨4847, 4975, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_133 :
    m9t01u_02_odBoxOk 5
      ⟨4975, 5103, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_134 :
    m9t01u_02_odBoxOk 5
      ⟨5103, 5231, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_135 :
    m9t01u_02_odBoxOk 5
      ⟨5231, 5359, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_136 :
    m9t01u_02_odBoxOk 5
      ⟨5359, 5487, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_137 :
    m9t01u_02_odBoxOk 5
      ⟨5487, 5615, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_138 :
    m9t01u_02_odBoxOk 5
      ⟨5615, 5871, 256, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_139 :
    m9t01u_02_odBoxOk 5
      ⟨5871, 6127, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_140 :
    m9t01u_02_odBoxOk 5
      ⟨6127, 6383, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_141 :
    m9t01u_02_odBoxOk 5
      ⟨6383, 6639, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_142 :
    m9t01u_02_odBoxOk 5
      ⟨6639, 6895, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_143 :
    m9t01u_02_odBoxOk 5
      ⟨6895, 7151, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_144 :
    m9t01u_02_odBoxOk 5
      ⟨7151, 7407, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_145 :
    m9t01u_02_odBoxOk 5
      ⟨7407, 7663, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_146 :
    m9t01u_02_odBoxOk 5
      ⟨7663, 7919, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_147 :
    m9t01u_02_odBoxOk 5
      ⟨7919, 8175, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_148 :
    m9t01u_02_odBoxOk 5
      ⟨8175, 8431, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_149 :
    m9t01u_02_odBoxOk 5
      ⟨8431, 8687, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_150 :
    m9t01u_02_odBoxOk 5
      ⟨8687, 8943, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_151 :
    m9t01u_02_odBoxOk 5
      ⟨8943, 9455, 256, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_152 :
    m9t01u_02_odBoxOk 5
      ⟨9455, 9967, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_153 :
    m9t01u_02_odBoxOk 5
      ⟨9967, 10479, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_154 :
    m9t01u_02_odBoxOk 5
      ⟨10479, 10991, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_155 :
    m9t01u_02_odBoxOk 5
      ⟨10991, 11503, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_156 :
    m9t01u_02_odBoxOk 5
      ⟨23006, 23791, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_157 :
    m9t01u_02_odBoxOk 5
      ⟨23791, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_02_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 5
      48 1
      1779 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 5
      48 1
      6 1 (m9t01u_02_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_59 <|
  hr
private theorem m9t01u_02_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 5
      48 1
      3375 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 5
      48 1
      1779 256 (m9t01u_02_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_119 <|
  hr
private theorem m9t01u_02_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 5
      48 1
      3375 256 m9t01u_02_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_od5_157 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t01u_02_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_pPos m9t01u_02_pNeg m9t01u_02_pPosCol m9t01u_02_pNegCol
      1032 1034 2770 2771 2000 5
      48 1
      6 1 m9t01u_02_od5_boxes = true :=
  m9t01u_02_od5_ok_s0 <|
  m9t01u_02_od5_ok_s1 <|
  m9t01u_02_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
