/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbbaCore

/-!
# Mixed Odd Chunk 4 for `[0.517656,0.5177]x[1.397875,1.397938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6sh_07bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bbbba_od4_0 :
    b6sh_07bbbba_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_1 :
    b6sh_07bbbba_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_2 :
    b6sh_07bbbba_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_3 :
    b6sh_07bbbba_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_4 :
    b6sh_07bbbba_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_5 :
    b6sh_07bbbba_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_6 :
    b6sh_07bbbba_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_7 :
    b6sh_07bbbba_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_8 :
    b6sh_07bbbba_odBoxOk 4
      ⟨88, 89, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_9 :
    b6sh_07bbbba_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_10 :
    b6sh_07bbbba_odBoxOk 4
      ⟨90, 91, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_11 :
    b6sh_07bbbba_odBoxOk 4
      ⟨91, 92, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_12 :
    b6sh_07bbbba_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_13 :
    b6sh_07bbbba_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_14 :
    b6sh_07bbbba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_15 :
    b6sh_07bbbba_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_16 :
    b6sh_07bbbba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_17 :
    b6sh_07bbbba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_18 :
    b6sh_07bbbba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_19 :
    b6sh_07bbbba_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_20 :
    b6sh_07bbbba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_21 :
    b6sh_07bbbba_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_22 :
    b6sh_07bbbba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_23 :
    b6sh_07bbbba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_24 :
    b6sh_07bbbba_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_25 :
    b6sh_07bbbba_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_26 :
    b6sh_07bbbba_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_27 :
    b6sh_07bbbba_odBoxOk 4
      ⟨780, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_28 :
    b6sh_07bbbba_odBoxOk 4
      ⟨781, 782, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_29 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1564, 1565, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_30 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1565, 1566, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_31 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1566, 1567, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_32 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1567, 1568, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_33 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1568, 1569, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_34 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1569, 1570, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_35 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_36 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1571, 1573, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_37 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1573, 1575, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_38 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1575, 1577, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_39 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1577, 1581, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_40 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1581, 1585, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_41 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1585, 1589, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_42 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1589, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_43 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1593, 1601, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_44 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1601, 1609, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_45 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1609, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_46 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1617, 1625, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_47 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1625, 1633, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_48 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1633, 1641, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_49 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1641, 1657, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_50 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1657, 1673, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_51 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1673, 1689, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_52 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1689, 1705, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_53 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1705, 1721, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_54 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1721, 1737, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_55 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1737, 1753, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_56 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1753, 1769, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_57 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1769, 1785, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_58 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1785, 1817, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_59 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1817, 1849, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_60 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1849, 1881, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_61 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1881, 1913, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_62 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1913, 1945, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_63 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1945, 1977, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_64 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1977, 2009, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_65 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2009, 2041, 256, 41, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_66 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2041, 2073, 256, 41, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_67 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2073, 2105, 256, 40, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_68 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2105, 2137, 256, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_69 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2137, 2169, 256, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_70 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2169, 2201, 256, 40, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_71 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2201, 2233, 256, 40, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_72 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2233, 2265, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_73 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2265, 2297, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_74 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2297, 2329, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_75 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2329, 2361, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_76 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2361, 2393, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_77 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2393, 2425, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_78 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2425, 2457, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_79 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2457, 2489, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_80 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2489, 2505, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_81 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2505, 2521, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_82 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2521, 2537, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_83 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2537, 2553, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_84 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2553, 2569, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_85 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2569, 2585, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_86 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2585, 2601, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_87 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2601, 2617, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_88 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2617, 2633, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_89 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2633, 2649, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_90 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2649, 2665, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_91 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2665, 2673, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_92 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2673, 2681, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_93 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2681, 2689, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_94 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2689, 2697, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_95 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2697, 2705, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_96 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2705, 2713, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_97 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2713, 2721, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_98 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2721, 2729, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_99 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2729, 2737, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_100 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2737, 2745, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_101 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2745, 2753, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_102 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2753, 2761, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_103 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2761, 2769, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_104 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2769, 2777, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_105 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2777, 2785, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_106 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2785, 2793, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_107 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2793, 2801, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_108 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2801, 2809, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_109 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2809, 2817, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_110 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2817, 2825, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_111 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2825, 2841, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_112 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2841, 2857, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_113 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2857, 2873, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_114 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2873, 2889, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_115 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2889, 2905, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_116 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2905, 2921, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_117 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2921, 2937, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_118 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2937, 2953, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_119 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2953, 2969, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_120 :
    b6sh_07bbbba_odBoxOk 4
      ⟨2969, 3001, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_121 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3001, 3033, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_122 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3033, 3065, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_123 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3065, 3097, 256, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_124 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3097, 3129, 256, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_125 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3129, 3161, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_126 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3161, 3193, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_127 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3193, 3225, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_128 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3225, 3257, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_129 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3257, 3289, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_130 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3289, 3321, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_131 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3321, 3385, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_132 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3385, 3449, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_133 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3449, 3513, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_134 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3513, 3577, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_135 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3577, 3641, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_136 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3641, 3705, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_137 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3705, 3769, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_138 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3769, 3833, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_139 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3833, 3897, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_140 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3897, 3961, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_141 :
    b6sh_07bbbba_odBoxOk 4
      ⟨3961, 4025, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_142 :
    b6sh_07bbbba_odBoxOk 4
      ⟨4025, 4089, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_143 :
    b6sh_07bbbba_odBoxOk 4
      ⟨4089, 4153, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_144 :
    b6sh_07bbbba_odBoxOk 4
      ⟨4153, 4281, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_145 :
    b6sh_07bbbba_odBoxOk 4
      ⟨4281, 4409, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_146 :
    b6sh_07bbbba_odBoxOk 4
      ⟨4409, 4537, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_147 :
    b6sh_07bbbba_odBoxOk 4
      ⟨4537, 4665, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_148 :
    b6sh_07bbbba_odBoxOk 4
      ⟨4665, 4793, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_149 :
    b6sh_07bbbba_odBoxOk 4
      ⟨4793, 4921, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_150 :
    b6sh_07bbbba_odBoxOk 4
      ⟨4921, 5049, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_151 :
    b6sh_07bbbba_odBoxOk 4
      ⟨5049, 5177, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_152 :
    b6sh_07bbbba_odBoxOk 4
      ⟨5177, 5305, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_153 :
    b6sh_07bbbba_odBoxOk 4
      ⟨5305, 5433, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_154 :
    b6sh_07bbbba_odBoxOk 4
      ⟨5433, 5561, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_155 :
    b6sh_07bbbba_odBoxOk 4
      ⟨5561, 5689, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_156 :
    b6sh_07bbbba_odBoxOk 4
      ⟨5689, 5817, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_157 :
    b6sh_07bbbba_odBoxOk 4
      ⟨5817, 5945, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_158 :
    b6sh_07bbbba_odBoxOk 4
      ⟨5945, 6201, 256, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_159 :
    b6sh_07bbbba_odBoxOk 4
      ⟨6201, 6457, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_160 :
    b6sh_07bbbba_odBoxOk 4
      ⟨6457, 6713, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_161 :
    b6sh_07bbbba_odBoxOk 4
      ⟨6713, 6969, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_162 :
    b6sh_07bbbba_odBoxOk 4
      ⟨6969, 7225, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_163 :
    b6sh_07bbbba_odBoxOk 4
      ⟨7225, 7481, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_164 :
    b6sh_07bbbba_odBoxOk 4
      ⟨7481, 7737, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_165 :
    b6sh_07bbbba_odBoxOk 4
      ⟨7737, 7993, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_166 :
    b6sh_07bbbba_odBoxOk 4
      ⟨7993, 8249, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_167 :
    b6sh_07bbbba_odBoxOk 4
      ⟨8249, 8505, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_168 :
    b6sh_07bbbba_odBoxOk 4
      ⟨8505, 8761, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_169 :
    b6sh_07bbbba_odBoxOk 4
      ⟨8761, 9017, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_170 :
    b6sh_07bbbba_odBoxOk 4
      ⟨9017, 9273, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_171 :
    b6sh_07bbbba_odBoxOk 4
      ⟨9273, 9529, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_172 :
    b6sh_07bbbba_odBoxOk 4
      ⟨9529, 9785, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_173 :
    b6sh_07bbbba_odBoxOk 4
      ⟨9785, 10041, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_174 :
    b6sh_07bbbba_odBoxOk 4
      ⟨10041, 10553, 256, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_175 :
    b6sh_07bbbba_odBoxOk 4
      ⟨10553, 11065, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_176 :
    b6sh_07bbbba_odBoxOk 4
      ⟨11065, 11577, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_177 :
    b6sh_07bbbba_odBoxOk 4
      ⟨23154, 23865, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_178 :
    b6sh_07bbbba_odBoxOk 4
      ⟨23865, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 4
      48 1
      1849 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 4
      48 1
      5 1 (b6sh_07bbbba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_59 <|
  hr
private theorem b6sh_07bbbba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 4
      48 1
      2969 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 4
      48 1
      1849 256 (b6sh_07bbbba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_119 <|
  hr
private theorem b6sh_07bbbba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 4
      48 1
      2969 256 b6sh_07bbbba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od4_178 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_07bbbba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 4
      48 1
      5 1 b6sh_07bbbba_od4_boxes = true :=
  b6sh_07bbbba_od4_ok_s0 <|
  b6sh_07bbbba_od4_ok_s1 <|
  b6sh_07bbbba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
