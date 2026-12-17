/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00baCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.3725,1.373]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9sbb_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00ba_od4_0 :
    m9sbb_00ba_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_1 :
    m9sbb_00ba_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_2 :
    m9sbb_00ba_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_3 :
    m9sbb_00ba_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_4 :
    m9sbb_00ba_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_5 :
    m9sbb_00ba_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_6 :
    m9sbb_00ba_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_7 :
    m9sbb_00ba_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_8 :
    m9sbb_00ba_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_9 :
    m9sbb_00ba_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_10 :
    m9sbb_00ba_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_11 :
    m9sbb_00ba_odBoxOk 4
      ⟨91, 92, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_12 :
    m9sbb_00ba_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_13 :
    m9sbb_00ba_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_14 :
    m9sbb_00ba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_15 :
    m9sbb_00ba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_16 :
    m9sbb_00ba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_17 :
    m9sbb_00ba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_18 :
    m9sbb_00ba_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_19 :
    m9sbb_00ba_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_20 :
    m9sbb_00ba_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_21 :
    m9sbb_00ba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_22 :
    m9sbb_00ba_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_23 :
    m9sbb_00ba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_24 :
    m9sbb_00ba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_25 :
    m9sbb_00ba_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_26 :
    m9sbb_00ba_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_27 :
    m9sbb_00ba_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_28 :
    m9sbb_00ba_odBoxOk 4
      ⟨779, 780, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_29 :
    m9sbb_00ba_odBoxOk 4
      ⟨780, 781, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_30 :
    m9sbb_00ba_odBoxOk 4
      ⟨1562, 1563, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_31 :
    m9sbb_00ba_odBoxOk 4
      ⟨1563, 1564, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_32 :
    m9sbb_00ba_odBoxOk 4
      ⟨1564, 1565, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_33 :
    m9sbb_00ba_odBoxOk 4
      ⟨1565, 1567, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_34 :
    m9sbb_00ba_odBoxOk 4
      ⟨1567, 1569, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_35 :
    m9sbb_00ba_odBoxOk 4
      ⟨1569, 1571, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_36 :
    m9sbb_00ba_odBoxOk 4
      ⟨1571, 1573, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_37 :
    m9sbb_00ba_odBoxOk 4
      ⟨1573, 1577, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_38 :
    m9sbb_00ba_odBoxOk 4
      ⟨1577, 1581, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_39 :
    m9sbb_00ba_odBoxOk 4
      ⟨1581, 1585, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_40 :
    m9sbb_00ba_odBoxOk 4
      ⟨1585, 1589, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_41 :
    m9sbb_00ba_odBoxOk 4
      ⟨1589, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_42 :
    m9sbb_00ba_odBoxOk 4
      ⟨1593, 1601, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_43 :
    m9sbb_00ba_odBoxOk 4
      ⟨1601, 1609, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_44 :
    m9sbb_00ba_odBoxOk 4
      ⟨1609, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_45 :
    m9sbb_00ba_odBoxOk 4
      ⟨1617, 1625, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_46 :
    m9sbb_00ba_odBoxOk 4
      ⟨1625, 1633, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_47 :
    m9sbb_00ba_odBoxOk 4
      ⟨1633, 1641, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_48 :
    m9sbb_00ba_odBoxOk 4
      ⟨1641, 1649, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_49 :
    m9sbb_00ba_odBoxOk 4
      ⟨1649, 1657, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_50 :
    m9sbb_00ba_odBoxOk 4
      ⟨1657, 1673, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_51 :
    m9sbb_00ba_odBoxOk 4
      ⟨1673, 1689, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_52 :
    m9sbb_00ba_odBoxOk 4
      ⟨1689, 1705, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_53 :
    m9sbb_00ba_odBoxOk 4
      ⟨1705, 1721, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_54 :
    m9sbb_00ba_odBoxOk 4
      ⟨1721, 1737, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_55 :
    m9sbb_00ba_odBoxOk 4
      ⟨1737, 1753, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_56 :
    m9sbb_00ba_odBoxOk 4
      ⟨1753, 1769, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_57 :
    m9sbb_00ba_odBoxOk 4
      ⟨1769, 1785, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_58 :
    m9sbb_00ba_odBoxOk 4
      ⟨1785, 1801, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_59 :
    m9sbb_00ba_odBoxOk 4
      ⟨1801, 1817, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_60 :
    m9sbb_00ba_odBoxOk 4
      ⟨1817, 1833, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_61 :
    m9sbb_00ba_odBoxOk 4
      ⟨1833, 1849, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_62 :
    m9sbb_00ba_odBoxOk 4
      ⟨1849, 1865, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_63 :
    m9sbb_00ba_odBoxOk 4
      ⟨1865, 1881, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_64 :
    m9sbb_00ba_odBoxOk 4
      ⟨1881, 1897, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_65 :
    m9sbb_00ba_odBoxOk 4
      ⟨1897, 1913, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_66 :
    m9sbb_00ba_odBoxOk 4
      ⟨1913, 1929, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_67 :
    m9sbb_00ba_odBoxOk 4
      ⟨1929, 1945, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_68 :
    m9sbb_00ba_odBoxOk 4
      ⟨1945, 1977, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_69 :
    m9sbb_00ba_odBoxOk 4
      ⟨1977, 2009, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_70 :
    m9sbb_00ba_odBoxOk 4
      ⟨2009, 2041, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_71 :
    m9sbb_00ba_odBoxOk 4
      ⟨2041, 2073, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_72 :
    m9sbb_00ba_odBoxOk 4
      ⟨2073, 2105, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_73 :
    m9sbb_00ba_odBoxOk 4
      ⟨2105, 2137, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_74 :
    m9sbb_00ba_odBoxOk 4
      ⟨2137, 2169, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_75 :
    m9sbb_00ba_odBoxOk 4
      ⟨2169, 2201, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_76 :
    m9sbb_00ba_odBoxOk 4
      ⟨2201, 2233, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_77 :
    m9sbb_00ba_odBoxOk 4
      ⟨2233, 2265, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_78 :
    m9sbb_00ba_odBoxOk 4
      ⟨2265, 2281, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_79 :
    m9sbb_00ba_odBoxOk 4
      ⟨2281, 2297, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_80 :
    m9sbb_00ba_odBoxOk 4
      ⟨2297, 2313, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_81 :
    m9sbb_00ba_odBoxOk 4
      ⟨2313, 2329, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_82 :
    m9sbb_00ba_odBoxOk 4
      ⟨2329, 2345, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_83 :
    m9sbb_00ba_odBoxOk 4
      ⟨2345, 2361, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_84 :
    m9sbb_00ba_odBoxOk 4
      ⟨2361, 2377, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_85 :
    m9sbb_00ba_odBoxOk 4
      ⟨2377, 2393, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_86 :
    m9sbb_00ba_odBoxOk 4
      ⟨2393, 2409, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_87 :
    m9sbb_00ba_odBoxOk 4
      ⟨2409, 2425, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_88 :
    m9sbb_00ba_odBoxOk 4
      ⟨2425, 2441, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_89 :
    m9sbb_00ba_odBoxOk 4
      ⟨2441, 2457, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_90 :
    m9sbb_00ba_odBoxOk 4
      ⟨2457, 2473, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_91 :
    m9sbb_00ba_odBoxOk 4
      ⟨2473, 2489, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_92 :
    m9sbb_00ba_odBoxOk 4
      ⟨2489, 2505, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_93 :
    m9sbb_00ba_odBoxOk 4
      ⟨2505, 2521, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_94 :
    m9sbb_00ba_odBoxOk 4
      ⟨2521, 2537, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_95 :
    m9sbb_00ba_odBoxOk 4
      ⟨2537, 2553, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_96 :
    m9sbb_00ba_odBoxOk 4
      ⟨2553, 2569, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_97 :
    m9sbb_00ba_odBoxOk 4
      ⟨2569, 2585, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_98 :
    m9sbb_00ba_odBoxOk 4
      ⟨2585, 2601, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_99 :
    m9sbb_00ba_odBoxOk 4
      ⟨2601, 2617, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_100 :
    m9sbb_00ba_odBoxOk 4
      ⟨2617, 2633, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_101 :
    m9sbb_00ba_odBoxOk 4
      ⟨2633, 2649, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_102 :
    m9sbb_00ba_odBoxOk 4
      ⟨2649, 2665, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_103 :
    m9sbb_00ba_odBoxOk 4
      ⟨2665, 2681, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_104 :
    m9sbb_00ba_odBoxOk 4
      ⟨2681, 2697, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_105 :
    m9sbb_00ba_odBoxOk 4
      ⟨2697, 2713, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_106 :
    m9sbb_00ba_odBoxOk 4
      ⟨2713, 2729, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_107 :
    m9sbb_00ba_odBoxOk 4
      ⟨2729, 2745, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_108 :
    m9sbb_00ba_odBoxOk 4
      ⟨2745, 2777, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_109 :
    m9sbb_00ba_odBoxOk 4
      ⟨2777, 2809, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_110 :
    m9sbb_00ba_odBoxOk 4
      ⟨2809, 2841, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_111 :
    m9sbb_00ba_odBoxOk 4
      ⟨2841, 2873, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_112 :
    m9sbb_00ba_odBoxOk 4
      ⟨2873, 2905, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_113 :
    m9sbb_00ba_odBoxOk 4
      ⟨2905, 2937, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_114 :
    m9sbb_00ba_odBoxOk 4
      ⟨2937, 2969, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_115 :
    m9sbb_00ba_odBoxOk 4
      ⟨2969, 3001, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_116 :
    m9sbb_00ba_odBoxOk 4
      ⟨3001, 3033, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_117 :
    m9sbb_00ba_odBoxOk 4
      ⟨3033, 3065, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_118 :
    m9sbb_00ba_odBoxOk 4
      ⟨3065, 3097, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_119 :
    m9sbb_00ba_odBoxOk 4
      ⟨3097, 3129, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_120 :
    m9sbb_00ba_odBoxOk 4
      ⟨3129, 3161, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_121 :
    m9sbb_00ba_odBoxOk 4
      ⟨3161, 3193, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_122 :
    m9sbb_00ba_odBoxOk 4
      ⟨3193, 3225, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_123 :
    m9sbb_00ba_odBoxOk 4
      ⟨3225, 3257, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_124 :
    m9sbb_00ba_odBoxOk 4
      ⟨3257, 3289, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_125 :
    m9sbb_00ba_odBoxOk 4
      ⟨3289, 3353, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_126 :
    m9sbb_00ba_odBoxOk 4
      ⟨3353, 3417, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_127 :
    m9sbb_00ba_odBoxOk 4
      ⟨3417, 3481, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_128 :
    m9sbb_00ba_odBoxOk 4
      ⟨3481, 3545, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_129 :
    m9sbb_00ba_odBoxOk 4
      ⟨3545, 3609, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_130 :
    m9sbb_00ba_odBoxOk 4
      ⟨3609, 3673, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_131 :
    m9sbb_00ba_odBoxOk 4
      ⟨3673, 3737, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_132 :
    m9sbb_00ba_odBoxOk 4
      ⟨3737, 3801, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_133 :
    m9sbb_00ba_odBoxOk 4
      ⟨3801, 3865, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_134 :
    m9sbb_00ba_odBoxOk 4
      ⟨3865, 3929, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_135 :
    m9sbb_00ba_odBoxOk 4
      ⟨3929, 3993, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_136 :
    m9sbb_00ba_odBoxOk 4
      ⟨3993, 4057, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_137 :
    m9sbb_00ba_odBoxOk 4
      ⟨4057, 4121, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_138 :
    m9sbb_00ba_odBoxOk 4
      ⟨4121, 4185, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_139 :
    m9sbb_00ba_odBoxOk 4
      ⟨4185, 4249, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_140 :
    m9sbb_00ba_odBoxOk 4
      ⟨4249, 4313, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_141 :
    m9sbb_00ba_odBoxOk 4
      ⟨4313, 4441, 256, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_142 :
    m9sbb_00ba_odBoxOk 4
      ⟨4441, 4569, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_143 :
    m9sbb_00ba_odBoxOk 4
      ⟨4569, 4697, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_144 :
    m9sbb_00ba_odBoxOk 4
      ⟨4697, 4825, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_145 :
    m9sbb_00ba_odBoxOk 4
      ⟨4825, 4953, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_146 :
    m9sbb_00ba_odBoxOk 4
      ⟨4953, 5081, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_147 :
    m9sbb_00ba_odBoxOk 4
      ⟨5081, 5209, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_148 :
    m9sbb_00ba_odBoxOk 4
      ⟨5209, 5337, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_149 :
    m9sbb_00ba_odBoxOk 4
      ⟨5337, 5465, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_150 :
    m9sbb_00ba_odBoxOk 4
      ⟨5465, 5593, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_151 :
    m9sbb_00ba_odBoxOk 4
      ⟨5593, 5721, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_152 :
    m9sbb_00ba_odBoxOk 4
      ⟨5721, 5849, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_153 :
    m9sbb_00ba_odBoxOk 4
      ⟨5849, 5977, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_154 :
    m9sbb_00ba_odBoxOk 4
      ⟨5977, 6105, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_155 :
    m9sbb_00ba_odBoxOk 4
      ⟨6105, 6233, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_156 :
    m9sbb_00ba_odBoxOk 4
      ⟨6233, 6361, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_157 :
    m9sbb_00ba_odBoxOk 4
      ⟨6361, 6489, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_158 :
    m9sbb_00ba_odBoxOk 4
      ⟨6489, 6617, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_159 :
    m9sbb_00ba_odBoxOk 4
      ⟨6617, 6873, 256, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_160 :
    m9sbb_00ba_odBoxOk 4
      ⟨6873, 7129, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_161 :
    m9sbb_00ba_odBoxOk 4
      ⟨7129, 7385, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_162 :
    m9sbb_00ba_odBoxOk 4
      ⟨7385, 7641, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_163 :
    m9sbb_00ba_odBoxOk 4
      ⟨7641, 7897, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_164 :
    m9sbb_00ba_odBoxOk 4
      ⟨7897, 8153, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_165 :
    m9sbb_00ba_odBoxOk 4
      ⟨8153, 8409, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_166 :
    m9sbb_00ba_odBoxOk 4
      ⟨8409, 8665, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_167 :
    m9sbb_00ba_odBoxOk 4
      ⟨8665, 8921, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_168 :
    m9sbb_00ba_odBoxOk 4
      ⟨8921, 9177, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_169 :
    m9sbb_00ba_odBoxOk 4
      ⟨9177, 9433, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_170 :
    m9sbb_00ba_odBoxOk 4
      ⟨9433, 9689, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_171 :
    m9sbb_00ba_odBoxOk 4
      ⟨9689, 9945, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_172 :
    m9sbb_00ba_odBoxOk 4
      ⟨9945, 10201, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_173 :
    m9sbb_00ba_odBoxOk 4
      ⟨10201, 10457, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_174 :
    m9sbb_00ba_odBoxOk 4
      ⟨10457, 10713, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_175 :
    m9sbb_00ba_odBoxOk 4
      ⟨10713, 10969, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_176 :
    m9sbb_00ba_odBoxOk 4
      ⟨10969, 11481, 256, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_177 :
    m9sbb_00ba_odBoxOk 4
      ⟨22962, 23769, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_178 :
    m9sbb_00ba_odBoxOk 4
      ⟨23769, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 4
      48 1
      1817 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 4
      48 1
      5 1 (m9sbb_00ba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_59 <|
  hr
private theorem m9sbb_00ba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 4
      48 1
      3129 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 4
      48 1
      1817 256 (m9sbb_00ba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_119 <|
  hr
private theorem m9sbb_00ba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 4
      48 1
      3129 256 m9sbb_00ba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od4_178 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sbb_00ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 4
      48 1
      5 1 m9sbb_00ba_od4_boxes = true :=
  m9sbb_00ba_od4_ok_s0 <|
  m9sbb_00ba_od4_ok_s1 <|
  m9sbb_00ba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
