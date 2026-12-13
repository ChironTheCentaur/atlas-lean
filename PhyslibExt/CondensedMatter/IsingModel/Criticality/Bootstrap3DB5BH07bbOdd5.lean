/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07bbCore

/-!
# Mixed Odd Chunk 5 for `[0.51805,0.5184]x[1.391094,1.3915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b5bh_07bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_07bb_od5_0 :
    b5bh_07bb_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_1 :
    b5bh_07bb_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_2 :
    b5bh_07bb_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_3 :
    b5bh_07bb_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_4 :
    b5bh_07bb_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_5 :
    b5bh_07bb_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_6 :
    b5bh_07bb_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_7 :
    b5bh_07bb_odBoxOk 5
      ⟨402, 403, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_8 :
    b5bh_07bb_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_9 :
    b5bh_07bb_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_10 :
    b5bh_07bb_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_11 :
    b5bh_07bb_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_12 :
    b5bh_07bb_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_13 :
    b5bh_07bb_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_14 :
    b5bh_07bb_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_15 :
    b5bh_07bb_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_16 :
    b5bh_07bb_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_17 :
    b5bh_07bb_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_18 :
    b5bh_07bb_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_19 :
    b5bh_07bb_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_20 :
    b5bh_07bb_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_21 :
    b5bh_07bb_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_22 :
    b5bh_07bb_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_23 :
    b5bh_07bb_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_24 :
    b5bh_07bb_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_25 :
    b5bh_07bb_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_26 :
    b5bh_07bb_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_27 :
    b5bh_07bb_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_28 :
    b5bh_07bb_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_29 :
    b5bh_07bb_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_30 :
    b5bh_07bb_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_31 :
    b5bh_07bb_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_32 :
    b5bh_07bb_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_33 :
    b5bh_07bb_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_34 :
    b5bh_07bb_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_35 :
    b5bh_07bb_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_36 :
    b5bh_07bb_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_37 :
    b5bh_07bb_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_38 :
    b5bh_07bb_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_39 :
    b5bh_07bb_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_40 :
    b5bh_07bb_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_41 :
    b5bh_07bb_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_42 :
    b5bh_07bb_odBoxOk 5
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_43 :
    b5bh_07bb_odBoxOk 5
      ⟨438, 439, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_44 :
    b5bh_07bb_odBoxOk 5
      ⟨439, 440, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_45 :
    b5bh_07bb_odBoxOk 5
      ⟨880, 881, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_46 :
    b5bh_07bb_odBoxOk 5
      ⟨881, 882, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_47 :
    b5bh_07bb_odBoxOk 5
      ⟨882, 883, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_48 :
    b5bh_07bb_odBoxOk 5
      ⟨883, 884, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_49 :
    b5bh_07bb_odBoxOk 5
      ⟨884, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_50 :
    b5bh_07bb_odBoxOk 5
      ⟨885, 886, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_51 :
    b5bh_07bb_odBoxOk 5
      ⟨886, 887, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_52 :
    b5bh_07bb_odBoxOk 5
      ⟨887, 888, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_53 :
    b5bh_07bb_odBoxOk 5
      ⟨888, 889, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_54 :
    b5bh_07bb_odBoxOk 5
      ⟨1778, 1779, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_55 :
    b5bh_07bb_odBoxOk 5
      ⟨1779, 1780, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_56 :
    b5bh_07bb_odBoxOk 5
      ⟨1780, 1781, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_57 :
    b5bh_07bb_odBoxOk 5
      ⟨1781, 1782, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_58 :
    b5bh_07bb_odBoxOk 5
      ⟨1782, 1783, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_59 :
    b5bh_07bb_odBoxOk 5
      ⟨1783, 1784, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_60 :
    b5bh_07bb_odBoxOk 5
      ⟨1784, 1785, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_61 :
    b5bh_07bb_odBoxOk 5
      ⟨1785, 1786, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_62 :
    b5bh_07bb_odBoxOk 5
      ⟨1786, 1787, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_63 :
    b5bh_07bb_odBoxOk 5
      ⟨1787, 1789, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_64 :
    b5bh_07bb_odBoxOk 5
      ⟨1789, 1791, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_65 :
    b5bh_07bb_odBoxOk 5
      ⟨1791, 1793, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_66 :
    b5bh_07bb_odBoxOk 5
      ⟨1793, 1795, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_67 :
    b5bh_07bb_odBoxOk 5
      ⟨1795, 1797, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_68 :
    b5bh_07bb_odBoxOk 5
      ⟨1797, 1799, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_69 :
    b5bh_07bb_odBoxOk 5
      ⟨1799, 1803, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_70 :
    b5bh_07bb_odBoxOk 5
      ⟨1803, 1807, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_71 :
    b5bh_07bb_odBoxOk 5
      ⟨1807, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_72 :
    b5bh_07bb_odBoxOk 5
      ⟨1811, 1815, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_73 :
    b5bh_07bb_odBoxOk 5
      ⟨1815, 1819, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_74 :
    b5bh_07bb_odBoxOk 5
      ⟨1819, 1823, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_75 :
    b5bh_07bb_odBoxOk 5
      ⟨1823, 1827, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_76 :
    b5bh_07bb_odBoxOk 5
      ⟨1827, 1835, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_77 :
    b5bh_07bb_odBoxOk 5
      ⟨1835, 1843, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_78 :
    b5bh_07bb_odBoxOk 5
      ⟨1843, 1851, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_79 :
    b5bh_07bb_odBoxOk 5
      ⟨1851, 1859, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_80 :
    b5bh_07bb_odBoxOk 5
      ⟨1859, 1867, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_81 :
    b5bh_07bb_odBoxOk 5
      ⟨1867, 1875, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_82 :
    b5bh_07bb_odBoxOk 5
      ⟨1875, 1883, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_83 :
    b5bh_07bb_odBoxOk 5
      ⟨1883, 1899, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_84 :
    b5bh_07bb_odBoxOk 5
      ⟨1899, 1915, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_85 :
    b5bh_07bb_odBoxOk 5
      ⟨1915, 1931, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_86 :
    b5bh_07bb_odBoxOk 5
      ⟨1931, 1947, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_87 :
    b5bh_07bb_odBoxOk 5
      ⟨1947, 1963, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_88 :
    b5bh_07bb_odBoxOk 5
      ⟨1963, 1979, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_89 :
    b5bh_07bb_odBoxOk 5
      ⟨1979, 1995, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_90 :
    b5bh_07bb_odBoxOk 5
      ⟨1995, 2011, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_91 :
    b5bh_07bb_odBoxOk 5
      ⟨2011, 2027, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_92 :
    b5bh_07bb_odBoxOk 5
      ⟨2027, 2059, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_93 :
    b5bh_07bb_odBoxOk 5
      ⟨2059, 2091, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_94 :
    b5bh_07bb_odBoxOk 5
      ⟨2091, 2123, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_95 :
    b5bh_07bb_odBoxOk 5
      ⟨2123, 2155, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_96 :
    b5bh_07bb_odBoxOk 5
      ⟨2155, 2187, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_97 :
    b5bh_07bb_odBoxOk 5
      ⟨2187, 2219, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_98 :
    b5bh_07bb_odBoxOk 5
      ⟨2219, 2251, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_99 :
    b5bh_07bb_odBoxOk 5
      ⟨2251, 2283, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_100 :
    b5bh_07bb_odBoxOk 5
      ⟨2283, 2315, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_101 :
    b5bh_07bb_odBoxOk 5
      ⟨2315, 2347, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_102 :
    b5bh_07bb_odBoxOk 5
      ⟨2347, 2411, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_103 :
    b5bh_07bb_odBoxOk 5
      ⟨2411, 2475, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_104 :
    b5bh_07bb_odBoxOk 5
      ⟨2475, 2539, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_105 :
    b5bh_07bb_odBoxOk 5
      ⟨2539, 2603, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_106 :
    b5bh_07bb_odBoxOk 5
      ⟨2603, 2667, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_107 :
    b5bh_07bb_odBoxOk 5
      ⟨2667, 2731, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_108 :
    b5bh_07bb_odBoxOk 5
      ⟨2731, 2795, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_109 :
    b5bh_07bb_odBoxOk 5
      ⟨2795, 2859, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_110 :
    b5bh_07bb_odBoxOk 5
      ⟨2859, 2923, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_111 :
    b5bh_07bb_odBoxOk 5
      ⟨2923, 2987, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_112 :
    b5bh_07bb_odBoxOk 5
      ⟨2987, 3051, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_113 :
    b5bh_07bb_odBoxOk 5
      ⟨3051, 3115, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_114 :
    b5bh_07bb_odBoxOk 5
      ⟨3115, 3179, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_115 :
    b5bh_07bb_odBoxOk 5
      ⟨3179, 3243, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_116 :
    b5bh_07bb_odBoxOk 5
      ⟨3243, 3371, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_117 :
    b5bh_07bb_odBoxOk 5
      ⟨3371, 3499, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_118 :
    b5bh_07bb_odBoxOk 5
      ⟨3499, 3627, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_119 :
    b5bh_07bb_odBoxOk 5
      ⟨3627, 3755, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_120 :
    b5bh_07bb_odBoxOk 5
      ⟨3755, 3883, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_121 :
    b5bh_07bb_odBoxOk 5
      ⟨3883, 4011, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_122 :
    b5bh_07bb_odBoxOk 5
      ⟨4011, 4139, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_123 :
    b5bh_07bb_odBoxOk 5
      ⟨4139, 4267, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_124 :
    b5bh_07bb_odBoxOk 5
      ⟨4267, 4395, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_125 :
    b5bh_07bb_odBoxOk 5
      ⟨4395, 4523, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_126 :
    b5bh_07bb_odBoxOk 5
      ⟨4523, 4651, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_127 :
    b5bh_07bb_odBoxOk 5
      ⟨4651, 4779, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_128 :
    b5bh_07bb_odBoxOk 5
      ⟨4779, 4907, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_129 :
    b5bh_07bb_odBoxOk 5
      ⟨4907, 5035, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_130 :
    b5bh_07bb_odBoxOk 5
      ⟨5035, 5291, 256, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_131 :
    b5bh_07bb_odBoxOk 5
      ⟨5291, 5547, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_132 :
    b5bh_07bb_odBoxOk 5
      ⟨5547, 5803, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_133 :
    b5bh_07bb_odBoxOk 5
      ⟨5803, 6059, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_134 :
    b5bh_07bb_odBoxOk 5
      ⟨6059, 6315, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_135 :
    b5bh_07bb_odBoxOk 5
      ⟨6315, 6571, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_136 :
    b5bh_07bb_odBoxOk 5
      ⟨6571, 6827, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_137 :
    b5bh_07bb_odBoxOk 5
      ⟨6827, 7083, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_138 :
    b5bh_07bb_odBoxOk 5
      ⟨7083, 7339, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_139 :
    b5bh_07bb_odBoxOk 5
      ⟨7339, 7595, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_140 :
    b5bh_07bb_odBoxOk 5
      ⟨7595, 8107, 256, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_141 :
    b5bh_07bb_odBoxOk 5
      ⟨8107, 8619, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_142 :
    b5bh_07bb_odBoxOk 5
      ⟨8619, 9131, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_143 :
    b5bh_07bb_odBoxOk 5
      ⟨9131, 9643, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_144 :
    b5bh_07bb_odBoxOk 5
      ⟨9643, 10155, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_145 :
    b5bh_07bb_odBoxOk 5
      ⟨10155, 10667, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_146 :
    b5bh_07bb_odBoxOk 5
      ⟨10667, 11179, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_147 :
    b5bh_07bb_odBoxOk 5
      ⟨11179, 11691, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_148 :
    b5bh_07bb_odBoxOk 5
      ⟨11691, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07bb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 5
      48 1
      1784 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 5
      48 1
      6 1 (b5bh_07bb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_59 <|
  hr
private theorem b5bh_07bb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 5
      48 1
      3755 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 5
      48 1
      1784 256 (b5bh_07bb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_119 <|
  hr
private theorem b5bh_07bb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 5
      48 1
      3755 256 b5bh_07bb_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07bb_od5_148 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_07bb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07bb_pPos b5bh_07bb_pNeg b5bh_07bb_pPosCol b5bh_07bb_pNegCol
      82888 82944 222575 222640 160000 5
      48 1
      6 1 b5bh_07bb_od5_boxes = true :=
  b5bh_07bb_od5_ok_s0 <|
  b5bh_07bb_od5_ok_s1 <|
  b5bh_07bb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
