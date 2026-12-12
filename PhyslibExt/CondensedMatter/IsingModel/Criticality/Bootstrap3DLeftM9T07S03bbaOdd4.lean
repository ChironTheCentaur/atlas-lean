/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03bbaCore

/-!
# Mixed Odd Chunk 4 for `[0.516875,0.517]x[1.39775,1.397875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t07s_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03bba_od4_0 :
    m9t07s_03bba_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_1 :
    m9t07s_03bba_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_2 :
    m9t07s_03bba_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_3 :
    m9t07s_03bba_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_4 :
    m9t07s_03bba_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_5 :
    m9t07s_03bba_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_6 :
    m9t07s_03bba_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_7 :
    m9t07s_03bba_odBoxOk 4
      ⟨177, 179, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_8 :
    m9t07s_03bba_odBoxOk 4
      ⟨179, 181, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_9 :
    m9t07s_03bba_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_10 :
    m9t07s_03bba_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_11 :
    m9t07s_03bba_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_12 :
    m9t07s_03bba_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_13 :
    m9t07s_03bba_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_14 :
    m9t07s_03bba_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_15 :
    m9t07s_03bba_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_16 :
    m9t07s_03bba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_17 :
    m9t07s_03bba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_18 :
    m9t07s_03bba_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_19 :
    m9t07s_03bba_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_20 :
    m9t07s_03bba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_21 :
    m9t07s_03bba_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_22 :
    m9t07s_03bba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_23 :
    m9t07s_03bba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_24 :
    m9t07s_03bba_odBoxOk 4
      ⟨388, 389, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_25 :
    m9t07s_03bba_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_26 :
    m9t07s_03bba_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_27 :
    m9t07s_03bba_odBoxOk 4
      ⟨780, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_28 :
    m9t07s_03bba_odBoxOk 4
      ⟨781, 782, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_29 :
    m9t07s_03bba_odBoxOk 4
      ⟨1564, 1565, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_30 :
    m9t07s_03bba_odBoxOk 4
      ⟨1565, 1566, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_31 :
    m9t07s_03bba_odBoxOk 4
      ⟨1566, 1567, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_32 :
    m9t07s_03bba_odBoxOk 4
      ⟨1567, 1568, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_33 :
    m9t07s_03bba_odBoxOk 4
      ⟨1568, 1569, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_34 :
    m9t07s_03bba_odBoxOk 4
      ⟨1569, 1570, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_35 :
    m9t07s_03bba_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_36 :
    m9t07s_03bba_odBoxOk 4
      ⟨1571, 1573, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_37 :
    m9t07s_03bba_odBoxOk 4
      ⟨1573, 1575, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_38 :
    m9t07s_03bba_odBoxOk 4
      ⟨1575, 1577, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_39 :
    m9t07s_03bba_odBoxOk 4
      ⟨1577, 1581, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_40 :
    m9t07s_03bba_odBoxOk 4
      ⟨1581, 1585, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_41 :
    m9t07s_03bba_odBoxOk 4
      ⟨1585, 1589, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_42 :
    m9t07s_03bba_odBoxOk 4
      ⟨1589, 1593, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_43 :
    m9t07s_03bba_odBoxOk 4
      ⟨1593, 1601, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_44 :
    m9t07s_03bba_odBoxOk 4
      ⟨1601, 1609, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_45 :
    m9t07s_03bba_odBoxOk 4
      ⟨1609, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_46 :
    m9t07s_03bba_odBoxOk 4
      ⟨1617, 1625, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_47 :
    m9t07s_03bba_odBoxOk 4
      ⟨1625, 1633, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_48 :
    m9t07s_03bba_odBoxOk 4
      ⟨1633, 1641, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_49 :
    m9t07s_03bba_odBoxOk 4
      ⟨1641, 1657, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_50 :
    m9t07s_03bba_odBoxOk 4
      ⟨1657, 1673, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_51 :
    m9t07s_03bba_odBoxOk 4
      ⟨1673, 1689, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_52 :
    m9t07s_03bba_odBoxOk 4
      ⟨1689, 1705, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_53 :
    m9t07s_03bba_odBoxOk 4
      ⟨1705, 1721, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_54 :
    m9t07s_03bba_odBoxOk 4
      ⟨1721, 1737, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_55 :
    m9t07s_03bba_odBoxOk 4
      ⟨1737, 1753, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_56 :
    m9t07s_03bba_odBoxOk 4
      ⟨1753, 1769, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_57 :
    m9t07s_03bba_odBoxOk 4
      ⟨1769, 1785, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_58 :
    m9t07s_03bba_odBoxOk 4
      ⟨1785, 1801, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_59 :
    m9t07s_03bba_odBoxOk 4
      ⟨1801, 1817, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_60 :
    m9t07s_03bba_odBoxOk 4
      ⟨1817, 1849, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_61 :
    m9t07s_03bba_odBoxOk 4
      ⟨1849, 1881, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_62 :
    m9t07s_03bba_odBoxOk 4
      ⟨1881, 1913, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_63 :
    m9t07s_03bba_odBoxOk 4
      ⟨1913, 1945, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_64 :
    m9t07s_03bba_odBoxOk 4
      ⟨1945, 1977, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_65 :
    m9t07s_03bba_odBoxOk 4
      ⟨1977, 2009, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_66 :
    m9t07s_03bba_odBoxOk 4
      ⟨2009, 2041, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_67 :
    m9t07s_03bba_odBoxOk 4
      ⟨2041, 2073, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_68 :
    m9t07s_03bba_odBoxOk 4
      ⟨2073, 2105, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_69 :
    m9t07s_03bba_odBoxOk 4
      ⟨2105, 2137, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_70 :
    m9t07s_03bba_odBoxOk 4
      ⟨2137, 2169, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_71 :
    m9t07s_03bba_odBoxOk 4
      ⟨2169, 2201, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_72 :
    m9t07s_03bba_odBoxOk 4
      ⟨2201, 2233, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_73 :
    m9t07s_03bba_odBoxOk 4
      ⟨2233, 2265, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_74 :
    m9t07s_03bba_odBoxOk 4
      ⟨2265, 2297, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_75 :
    m9t07s_03bba_odBoxOk 4
      ⟨2297, 2329, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_76 :
    m9t07s_03bba_odBoxOk 4
      ⟨2329, 2361, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_77 :
    m9t07s_03bba_odBoxOk 4
      ⟨2361, 2393, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_78 :
    m9t07s_03bba_odBoxOk 4
      ⟨2393, 2425, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_79 :
    m9t07s_03bba_odBoxOk 4
      ⟨2425, 2457, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_80 :
    m9t07s_03bba_odBoxOk 4
      ⟨2457, 2473, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_81 :
    m9t07s_03bba_odBoxOk 4
      ⟨2473, 2489, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_82 :
    m9t07s_03bba_odBoxOk 4
      ⟨2489, 2505, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_83 :
    m9t07s_03bba_odBoxOk 4
      ⟨2505, 2521, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_84 :
    m9t07s_03bba_odBoxOk 4
      ⟨2521, 2537, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_85 :
    m9t07s_03bba_odBoxOk 4
      ⟨2537, 2553, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_86 :
    m9t07s_03bba_odBoxOk 4
      ⟨2553, 2569, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_87 :
    m9t07s_03bba_odBoxOk 4
      ⟨2569, 2585, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_88 :
    m9t07s_03bba_odBoxOk 4
      ⟨2585, 2601, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_89 :
    m9t07s_03bba_odBoxOk 4
      ⟨2601, 2617, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_90 :
    m9t07s_03bba_odBoxOk 4
      ⟨2617, 2633, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_91 :
    m9t07s_03bba_odBoxOk 4
      ⟨2633, 2649, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_92 :
    m9t07s_03bba_odBoxOk 4
      ⟨2649, 2665, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_93 :
    m9t07s_03bba_odBoxOk 4
      ⟨2665, 2681, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_94 :
    m9t07s_03bba_odBoxOk 4
      ⟨2681, 2697, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_95 :
    m9t07s_03bba_odBoxOk 4
      ⟨2697, 2705, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_96 :
    m9t07s_03bba_odBoxOk 4
      ⟨2705, 2713, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_97 :
    m9t07s_03bba_odBoxOk 4
      ⟨2713, 2721, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_98 :
    m9t07s_03bba_odBoxOk 4
      ⟨2721, 2729, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_99 :
    m9t07s_03bba_odBoxOk 4
      ⟨2729, 2737, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_100 :
    m9t07s_03bba_odBoxOk 4
      ⟨2737, 2745, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_101 :
    m9t07s_03bba_odBoxOk 4
      ⟨2745, 2753, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_102 :
    m9t07s_03bba_odBoxOk 4
      ⟨2753, 2761, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_103 :
    m9t07s_03bba_odBoxOk 4
      ⟨2761, 2769, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_104 :
    m9t07s_03bba_odBoxOk 4
      ⟨2769, 2777, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_105 :
    m9t07s_03bba_odBoxOk 4
      ⟨2777, 2785, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_106 :
    m9t07s_03bba_odBoxOk 4
      ⟨2785, 2793, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_107 :
    m9t07s_03bba_odBoxOk 4
      ⟨2793, 2801, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_108 :
    m9t07s_03bba_odBoxOk 4
      ⟨2801, 2809, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_109 :
    m9t07s_03bba_odBoxOk 4
      ⟨2809, 2817, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_110 :
    m9t07s_03bba_odBoxOk 4
      ⟨2817, 2833, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_111 :
    m9t07s_03bba_odBoxOk 4
      ⟨2833, 2849, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_112 :
    m9t07s_03bba_odBoxOk 4
      ⟨2849, 2865, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_113 :
    m9t07s_03bba_odBoxOk 4
      ⟨2865, 2881, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_114 :
    m9t07s_03bba_odBoxOk 4
      ⟨2881, 2897, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_115 :
    m9t07s_03bba_odBoxOk 4
      ⟨2897, 2913, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_116 :
    m9t07s_03bba_odBoxOk 4
      ⟨2913, 2929, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_117 :
    m9t07s_03bba_odBoxOk 4
      ⟨2929, 2945, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_118 :
    m9t07s_03bba_odBoxOk 4
      ⟨2945, 2961, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_119 :
    m9t07s_03bba_odBoxOk 4
      ⟨2961, 2977, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_120 :
    m9t07s_03bba_odBoxOk 4
      ⟨2977, 2993, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_121 :
    m9t07s_03bba_odBoxOk 4
      ⟨2993, 3025, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_122 :
    m9t07s_03bba_odBoxOk 4
      ⟨3025, 3057, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_123 :
    m9t07s_03bba_odBoxOk 4
      ⟨3057, 3089, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_124 :
    m9t07s_03bba_odBoxOk 4
      ⟨3089, 3121, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_125 :
    m9t07s_03bba_odBoxOk 4
      ⟨3121, 3153, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_126 :
    m9t07s_03bba_odBoxOk 4
      ⟨3153, 3185, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_127 :
    m9t07s_03bba_odBoxOk 4
      ⟨3185, 3217, 256, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_128 :
    m9t07s_03bba_odBoxOk 4
      ⟨3217, 3249, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_129 :
    m9t07s_03bba_odBoxOk 4
      ⟨3249, 3281, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_130 :
    m9t07s_03bba_odBoxOk 4
      ⟨3281, 3313, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_131 :
    m9t07s_03bba_odBoxOk 4
      ⟨3313, 3345, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_132 :
    m9t07s_03bba_odBoxOk 4
      ⟨3345, 3409, 256, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_133 :
    m9t07s_03bba_odBoxOk 4
      ⟨3409, 3473, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_134 :
    m9t07s_03bba_odBoxOk 4
      ⟨3473, 3537, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_135 :
    m9t07s_03bba_odBoxOk 4
      ⟨3537, 3601, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_136 :
    m9t07s_03bba_odBoxOk 4
      ⟨3601, 3665, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_137 :
    m9t07s_03bba_odBoxOk 4
      ⟨3665, 3729, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_138 :
    m9t07s_03bba_odBoxOk 4
      ⟨3729, 3793, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_139 :
    m9t07s_03bba_odBoxOk 4
      ⟨3793, 3857, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_140 :
    m9t07s_03bba_odBoxOk 4
      ⟨3857, 3921, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_141 :
    m9t07s_03bba_odBoxOk 4
      ⟨3921, 3985, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_142 :
    m9t07s_03bba_odBoxOk 4
      ⟨3985, 4049, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_143 :
    m9t07s_03bba_odBoxOk 4
      ⟨4049, 4113, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_144 :
    m9t07s_03bba_odBoxOk 4
      ⟨4113, 4177, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_145 :
    m9t07s_03bba_odBoxOk 4
      ⟨4177, 4305, 256, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_146 :
    m9t07s_03bba_odBoxOk 4
      ⟨4305, 4433, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_147 :
    m9t07s_03bba_odBoxOk 4
      ⟨4433, 4561, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_148 :
    m9t07s_03bba_odBoxOk 4
      ⟨4561, 4689, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_149 :
    m9t07s_03bba_odBoxOk 4
      ⟨4689, 4817, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_150 :
    m9t07s_03bba_odBoxOk 4
      ⟨4817, 4945, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_151 :
    m9t07s_03bba_odBoxOk 4
      ⟨4945, 5073, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_152 :
    m9t07s_03bba_odBoxOk 4
      ⟨5073, 5201, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_153 :
    m9t07s_03bba_odBoxOk 4
      ⟨5201, 5329, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_154 :
    m9t07s_03bba_odBoxOk 4
      ⟨5329, 5457, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_155 :
    m9t07s_03bba_odBoxOk 4
      ⟨5457, 5585, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_156 :
    m9t07s_03bba_odBoxOk 4
      ⟨5585, 5713, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_157 :
    m9t07s_03bba_odBoxOk 4
      ⟨5713, 5841, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_158 :
    m9t07s_03bba_odBoxOk 4
      ⟨5841, 5969, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_159 :
    m9t07s_03bba_odBoxOk 4
      ⟨5969, 6097, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_160 :
    m9t07s_03bba_odBoxOk 4
      ⟨6097, 6353, 256, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_161 :
    m9t07s_03bba_odBoxOk 4
      ⟨6353, 6609, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_162 :
    m9t07s_03bba_odBoxOk 4
      ⟨6609, 6865, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_163 :
    m9t07s_03bba_odBoxOk 4
      ⟨6865, 7121, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_164 :
    m9t07s_03bba_odBoxOk 4
      ⟨7121, 7377, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_165 :
    m9t07s_03bba_odBoxOk 4
      ⟨7377, 7633, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_166 :
    m9t07s_03bba_odBoxOk 4
      ⟨7633, 7889, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_167 :
    m9t07s_03bba_odBoxOk 4
      ⟨7889, 8145, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_168 :
    m9t07s_03bba_odBoxOk 4
      ⟨8145, 8401, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_169 :
    m9t07s_03bba_odBoxOk 4
      ⟨8401, 8657, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_170 :
    m9t07s_03bba_odBoxOk 4
      ⟨8657, 8913, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_171 :
    m9t07s_03bba_odBoxOk 4
      ⟨8913, 9169, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_172 :
    m9t07s_03bba_odBoxOk 4
      ⟨9169, 9425, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_173 :
    m9t07s_03bba_odBoxOk 4
      ⟨9425, 9681, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_174 :
    m9t07s_03bba_odBoxOk 4
      ⟨9681, 9937, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_175 :
    m9t07s_03bba_odBoxOk 4
      ⟨9937, 10449, 256, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_176 :
    m9t07s_03bba_odBoxOk 4
      ⟨10449, 10961, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_177 :
    m9t07s_03bba_odBoxOk 4
      ⟨10961, 11473, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_178 :
    m9t07s_03bba_odBoxOk 4
      ⟨22946, 23761, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_179 :
    m9t07s_03bba_odBoxOk 4
      ⟨23761, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 4
      48 1
      1817 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 4
      48 1
      5 1 (m9t07s_03bba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_59 <|
  hr
private theorem m9t07s_03bba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 4
      48 1
      2977 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 4
      48 1
      1817 256 (m9t07s_03bba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_119 <|
  hr
private theorem m9t07s_03bba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 4
      48 1
      2977 256 m9t07s_03bba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od4_179 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07s_03bba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 4
      48 1
      5 1 m9t07s_03bba_od4_boxes = true :=
  m9t07s_03bba_od4_ok_s0 <|
  m9t07s_03bba_od4_ok_s1 <|
  m9t07s_03bba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
