/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB07bbbCore

/-!
# Mixed Odd Chunk 5 for `[0.51675,0.517]x[1.371719,1.3725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9aab_07bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_07bbb_od5_0 :
    m9aab_07bbb_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_1 :
    m9aab_07bbb_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_2 :
    m9aab_07bbb_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_3 :
    m9aab_07bbb_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_4 :
    m9aab_07bbb_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_5 :
    m9aab_07bbb_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_6 :
    m9aab_07bbb_odBoxOk 5
      ⟨200, 201, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_7 :
    m9aab_07bbb_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_8 :
    m9aab_07bbb_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_9 :
    m9aab_07bbb_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_10 :
    m9aab_07bbb_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_11 :
    m9aab_07bbb_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_12 :
    m9aab_07bbb_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_13 :
    m9aab_07bbb_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_14 :
    m9aab_07bbb_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_15 :
    m9aab_07bbb_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_16 :
    m9aab_07bbb_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_17 :
    m9aab_07bbb_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_18 :
    m9aab_07bbb_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_19 :
    m9aab_07bbb_odBoxOk 5
      ⟨414, 415, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_20 :
    m9aab_07bbb_odBoxOk 5
      ⟨415, 416, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_21 :
    m9aab_07bbb_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_22 :
    m9aab_07bbb_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_23 :
    m9aab_07bbb_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_24 :
    m9aab_07bbb_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_25 :
    m9aab_07bbb_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_26 :
    m9aab_07bbb_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_27 :
    m9aab_07bbb_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_28 :
    m9aab_07bbb_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_29 :
    m9aab_07bbb_odBoxOk 5
      ⟨212, 213, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_30 :
    m9aab_07bbb_odBoxOk 5
      ⟨213, 214, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_31 :
    m9aab_07bbb_odBoxOk 5
      ⟨214, 215, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_32 :
    m9aab_07bbb_odBoxOk 5
      ⟨215, 216, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_33 :
    m9aab_07bbb_odBoxOk 5
      ⟨216, 217, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_34 :
    m9aab_07bbb_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_35 :
    m9aab_07bbb_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_36 :
    m9aab_07bbb_odBoxOk 5
      ⟨436, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_37 :
    m9aab_07bbb_odBoxOk 5
      ⟨437, 438, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_38 :
    m9aab_07bbb_odBoxOk 5
      ⟨438, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_39 :
    m9aab_07bbb_odBoxOk 5
      ⟨439, 440, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_40 :
    m9aab_07bbb_odBoxOk 5
      ⟨440, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_41 :
    m9aab_07bbb_odBoxOk 5
      ⟨441, 442, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_42 :
    m9aab_07bbb_odBoxOk 5
      ⟨442, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_43 :
    m9aab_07bbb_odBoxOk 5
      ⟨443, 444, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_44 :
    m9aab_07bbb_odBoxOk 5
      ⟨444, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_45 :
    m9aab_07bbb_odBoxOk 5
      ⟨445, 446, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_46 :
    m9aab_07bbb_odBoxOk 5
      ⟨446, 447, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_47 :
    m9aab_07bbb_odBoxOk 5
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_48 :
    m9aab_07bbb_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_49 :
    m9aab_07bbb_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_50 :
    m9aab_07bbb_odBoxOk 5
      ⟨897, 898, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_51 :
    m9aab_07bbb_odBoxOk 5
      ⟨898, 899, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_52 :
    m9aab_07bbb_odBoxOk 5
      ⟨899, 900, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_53 :
    m9aab_07bbb_odBoxOk 5
      ⟨1800, 1801, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_54 :
    m9aab_07bbb_odBoxOk 5
      ⟨1801, 1802, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_55 :
    m9aab_07bbb_odBoxOk 5
      ⟨1802, 1803, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_56 :
    m9aab_07bbb_odBoxOk 5
      ⟨1803, 1804, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_57 :
    m9aab_07bbb_odBoxOk 5
      ⟨1804, 1805, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_58 :
    m9aab_07bbb_odBoxOk 5
      ⟨1805, 1806, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_59 :
    m9aab_07bbb_odBoxOk 5
      ⟨1806, 1807, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_60 :
    m9aab_07bbb_odBoxOk 5
      ⟨1807, 1808, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_61 :
    m9aab_07bbb_odBoxOk 5
      ⟨1808, 1809, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_62 :
    m9aab_07bbb_odBoxOk 5
      ⟨1809, 1810, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_63 :
    m9aab_07bbb_odBoxOk 5
      ⟨1810, 1811, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_64 :
    m9aab_07bbb_odBoxOk 5
      ⟨1811, 1813, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_65 :
    m9aab_07bbb_odBoxOk 5
      ⟨1813, 1815, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_66 :
    m9aab_07bbb_odBoxOk 5
      ⟨1815, 1817, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_67 :
    m9aab_07bbb_odBoxOk 5
      ⟨1817, 1819, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_68 :
    m9aab_07bbb_odBoxOk 5
      ⟨1819, 1821, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_69 :
    m9aab_07bbb_odBoxOk 5
      ⟨1821, 1825, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_70 :
    m9aab_07bbb_odBoxOk 5
      ⟨1825, 1829, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_71 :
    m9aab_07bbb_odBoxOk 5
      ⟨1829, 1833, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_72 :
    m9aab_07bbb_odBoxOk 5
      ⟨1833, 1837, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_73 :
    m9aab_07bbb_odBoxOk 5
      ⟨1837, 1841, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_74 :
    m9aab_07bbb_odBoxOk 5
      ⟨1841, 1845, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_75 :
    m9aab_07bbb_odBoxOk 5
      ⟨1845, 1849, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_76 :
    m9aab_07bbb_odBoxOk 5
      ⟨1849, 1857, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_77 :
    m9aab_07bbb_odBoxOk 5
      ⟨1857, 1865, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_78 :
    m9aab_07bbb_odBoxOk 5
      ⟨1865, 1873, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_79 :
    m9aab_07bbb_odBoxOk 5
      ⟨1873, 1881, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_80 :
    m9aab_07bbb_odBoxOk 5
      ⟨1881, 1889, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_81 :
    m9aab_07bbb_odBoxOk 5
      ⟨1889, 1897, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_82 :
    m9aab_07bbb_odBoxOk 5
      ⟨1897, 1905, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_83 :
    m9aab_07bbb_odBoxOk 5
      ⟨1905, 1921, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_84 :
    m9aab_07bbb_odBoxOk 5
      ⟨1921, 1937, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_85 :
    m9aab_07bbb_odBoxOk 5
      ⟨1937, 1953, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_86 :
    m9aab_07bbb_odBoxOk 5
      ⟨1953, 1969, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_87 :
    m9aab_07bbb_odBoxOk 5
      ⟨1969, 1985, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_88 :
    m9aab_07bbb_odBoxOk 5
      ⟨1985, 2001, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_89 :
    m9aab_07bbb_odBoxOk 5
      ⟨2001, 2017, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_90 :
    m9aab_07bbb_odBoxOk 5
      ⟨2017, 2033, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_91 :
    m9aab_07bbb_odBoxOk 5
      ⟨2033, 2049, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_92 :
    m9aab_07bbb_odBoxOk 5
      ⟨2049, 2081, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_93 :
    m9aab_07bbb_odBoxOk 5
      ⟨2081, 2113, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_94 :
    m9aab_07bbb_odBoxOk 5
      ⟨2113, 2145, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_95 :
    m9aab_07bbb_odBoxOk 5
      ⟨2145, 2177, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_96 :
    m9aab_07bbb_odBoxOk 5
      ⟨2177, 2209, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_97 :
    m9aab_07bbb_odBoxOk 5
      ⟨2209, 2241, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_98 :
    m9aab_07bbb_odBoxOk 5
      ⟨2241, 2273, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_99 :
    m9aab_07bbb_odBoxOk 5
      ⟨2273, 2305, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_100 :
    m9aab_07bbb_odBoxOk 5
      ⟨2305, 2337, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_101 :
    m9aab_07bbb_odBoxOk 5
      ⟨2337, 2369, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_102 :
    m9aab_07bbb_odBoxOk 5
      ⟨2369, 2401, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_103 :
    m9aab_07bbb_odBoxOk 5
      ⟨2401, 2465, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_104 :
    m9aab_07bbb_odBoxOk 5
      ⟨2465, 2529, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_105 :
    m9aab_07bbb_odBoxOk 5
      ⟨2529, 2593, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_106 :
    m9aab_07bbb_odBoxOk 5
      ⟨2593, 2657, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_107 :
    m9aab_07bbb_odBoxOk 5
      ⟨2657, 2721, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_108 :
    m9aab_07bbb_odBoxOk 5
      ⟨2721, 2785, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_109 :
    m9aab_07bbb_odBoxOk 5
      ⟨2785, 2849, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_110 :
    m9aab_07bbb_odBoxOk 5
      ⟨2849, 2913, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_111 :
    m9aab_07bbb_odBoxOk 5
      ⟨2913, 2977, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_112 :
    m9aab_07bbb_odBoxOk 5
      ⟨2977, 3041, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_113 :
    m9aab_07bbb_odBoxOk 5
      ⟨3041, 3105, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_114 :
    m9aab_07bbb_odBoxOk 5
      ⟨3105, 3169, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_115 :
    m9aab_07bbb_odBoxOk 5
      ⟨3169, 3233, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_116 :
    m9aab_07bbb_odBoxOk 5
      ⟨3233, 3297, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_117 :
    m9aab_07bbb_odBoxOk 5
      ⟨3297, 3361, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_118 :
    m9aab_07bbb_odBoxOk 5
      ⟨3361, 3425, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_119 :
    m9aab_07bbb_odBoxOk 5
      ⟨3425, 3489, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_120 :
    m9aab_07bbb_odBoxOk 5
      ⟨3489, 3553, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_121 :
    m9aab_07bbb_odBoxOk 5
      ⟨3553, 3681, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_122 :
    m9aab_07bbb_odBoxOk 5
      ⟨3681, 3809, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_123 :
    m9aab_07bbb_odBoxOk 5
      ⟨3809, 3937, 256, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_124 :
    m9aab_07bbb_odBoxOk 5
      ⟨3937, 4065, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_125 :
    m9aab_07bbb_odBoxOk 5
      ⟨4065, 4193, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_126 :
    m9aab_07bbb_odBoxOk 5
      ⟨4193, 4321, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_127 :
    m9aab_07bbb_odBoxOk 5
      ⟨4321, 4449, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_128 :
    m9aab_07bbb_odBoxOk 5
      ⟨4449, 4577, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_129 :
    m9aab_07bbb_odBoxOk 5
      ⟨4577, 4705, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_130 :
    m9aab_07bbb_odBoxOk 5
      ⟨4705, 4833, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_131 :
    m9aab_07bbb_odBoxOk 5
      ⟨4833, 4961, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_132 :
    m9aab_07bbb_odBoxOk 5
      ⟨4961, 5089, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_133 :
    m9aab_07bbb_odBoxOk 5
      ⟨5089, 5217, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_134 :
    m9aab_07bbb_odBoxOk 5
      ⟨5217, 5345, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_135 :
    m9aab_07bbb_odBoxOk 5
      ⟨5345, 5601, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_136 :
    m9aab_07bbb_odBoxOk 5
      ⟨5601, 5857, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_137 :
    m9aab_07bbb_odBoxOk 5
      ⟨5857, 6113, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_138 :
    m9aab_07bbb_odBoxOk 5
      ⟨6113, 6369, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_139 :
    m9aab_07bbb_odBoxOk 5
      ⟨6369, 6625, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_140 :
    m9aab_07bbb_odBoxOk 5
      ⟨6625, 6881, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_141 :
    m9aab_07bbb_odBoxOk 5
      ⟨6881, 7137, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_142 :
    m9aab_07bbb_odBoxOk 5
      ⟨7137, 7393, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_143 :
    m9aab_07bbb_odBoxOk 5
      ⟨7393, 7649, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_144 :
    m9aab_07bbb_odBoxOk 5
      ⟨7649, 7905, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_145 :
    m9aab_07bbb_odBoxOk 5
      ⟨7905, 8417, 256, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_146 :
    m9aab_07bbb_odBoxOk 5
      ⟨8417, 8929, 256, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_147 :
    m9aab_07bbb_odBoxOk 5
      ⟨8929, 9441, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_148 :
    m9aab_07bbb_odBoxOk 5
      ⟨9441, 9953, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_149 :
    m9aab_07bbb_odBoxOk 5
      ⟨9953, 10465, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_150 :
    m9aab_07bbb_odBoxOk 5
      ⟨10465, 10977, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_151 :
    m9aab_07bbb_odBoxOk 5
      ⟨10977, 11489, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_152 :
    m9aab_07bbb_odBoxOk 5
      ⟨11489, 12288, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 5
      48 1
      1807 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 5
      48 1
      6 1 (m9aab_07bbb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_59 <|
  hr
private theorem m9aab_07bbb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 5
      48 1
      3489 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 5
      48 1
      1807 256 (m9aab_07bbb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_119 <|
  hr
private theorem m9aab_07bbb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 5
      48 1
      3489 256 m9aab_07bbb_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od5_152 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_07bbb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 5
      48 1
      6 1 m9aab_07bbb_od5_boxes = true :=
  m9aab_07bbb_od5_ok_s0 <|
  m9aab_07bbb_od5_ok_s1 <|
  m9aab_07bbb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
