/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.5184]x[1.383969,1.384437]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5bl_04bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04bb_od4_0 :
    b5bl_04bb_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_1 :
    b5bl_04bb_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_2 :
    b5bl_04bb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_3 :
    b5bl_04bb_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_4 :
    b5bl_04bb_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_5 :
    b5bl_04bb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_6 :
    b5bl_04bb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_7 :
    b5bl_04bb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_8 :
    b5bl_04bb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_9 :
    b5bl_04bb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_10 :
    b5bl_04bb_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_11 :
    b5bl_04bb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_12 :
    b5bl_04bb_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_13 :
    b5bl_04bb_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_14 :
    b5bl_04bb_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_15 :
    b5bl_04bb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_16 :
    b5bl_04bb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_17 :
    b5bl_04bb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_18 :
    b5bl_04bb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_19 :
    b5bl_04bb_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_20 :
    b5bl_04bb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_21 :
    b5bl_04bb_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_22 :
    b5bl_04bb_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_23 :
    b5bl_04bb_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_24 :
    b5bl_04bb_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_25 :
    b5bl_04bb_odBoxOk 4
      ⟨778, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_26 :
    b5bl_04bb_odBoxOk 4
      ⟨779, 780, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_27 :
    b5bl_04bb_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_28 :
    b5bl_04bb_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_29 :
    b5bl_04bb_odBoxOk 4
      ⟨782, 783, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_30 :
    b5bl_04bb_odBoxOk 4
      ⟨1566, 1567, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_31 :
    b5bl_04bb_odBoxOk 4
      ⟨1567, 1568, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_32 :
    b5bl_04bb_odBoxOk 4
      ⟨1568, 1569, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_33 :
    b5bl_04bb_odBoxOk 4
      ⟨1569, 1570, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_34 :
    b5bl_04bb_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_35 :
    b5bl_04bb_odBoxOk 4
      ⟨1571, 1572, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_36 :
    b5bl_04bb_odBoxOk 4
      ⟨1572, 1573, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_37 :
    b5bl_04bb_odBoxOk 4
      ⟨1573, 1575, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_38 :
    b5bl_04bb_odBoxOk 4
      ⟨1575, 1577, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_39 :
    b5bl_04bb_odBoxOk 4
      ⟨1577, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_40 :
    b5bl_04bb_odBoxOk 4
      ⟨1579, 1581, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_41 :
    b5bl_04bb_odBoxOk 4
      ⟨1581, 1585, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_42 :
    b5bl_04bb_odBoxOk 4
      ⟨1585, 1589, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_43 :
    b5bl_04bb_odBoxOk 4
      ⟨1589, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_44 :
    b5bl_04bb_odBoxOk 4
      ⟨1593, 1597, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_45 :
    b5bl_04bb_odBoxOk 4
      ⟨1597, 1601, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_46 :
    b5bl_04bb_odBoxOk 4
      ⟨1601, 1609, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_47 :
    b5bl_04bb_odBoxOk 4
      ⟨1609, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_48 :
    b5bl_04bb_odBoxOk 4
      ⟨1617, 1625, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_49 :
    b5bl_04bb_odBoxOk 4
      ⟨1625, 1633, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_50 :
    b5bl_04bb_odBoxOk 4
      ⟨1633, 1641, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_51 :
    b5bl_04bb_odBoxOk 4
      ⟨1641, 1649, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_52 :
    b5bl_04bb_odBoxOk 4
      ⟨1649, 1657, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_53 :
    b5bl_04bb_odBoxOk 4
      ⟨1657, 1665, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_54 :
    b5bl_04bb_odBoxOk 4
      ⟨1665, 1681, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_55 :
    b5bl_04bb_odBoxOk 4
      ⟨1681, 1697, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_56 :
    b5bl_04bb_odBoxOk 4
      ⟨1697, 1713, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_57 :
    b5bl_04bb_odBoxOk 4
      ⟨1713, 1729, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_58 :
    b5bl_04bb_odBoxOk 4
      ⟨1729, 1745, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_59 :
    b5bl_04bb_odBoxOk 4
      ⟨1745, 1761, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_60 :
    b5bl_04bb_odBoxOk 4
      ⟨1761, 1777, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_61 :
    b5bl_04bb_odBoxOk 4
      ⟨1777, 1793, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_62 :
    b5bl_04bb_odBoxOk 4
      ⟨1793, 1809, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_63 :
    b5bl_04bb_odBoxOk 4
      ⟨1809, 1825, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_64 :
    b5bl_04bb_odBoxOk 4
      ⟨1825, 1841, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_65 :
    b5bl_04bb_odBoxOk 4
      ⟨1841, 1857, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_66 :
    b5bl_04bb_odBoxOk 4
      ⟨1857, 1873, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_67 :
    b5bl_04bb_odBoxOk 4
      ⟨1873, 1889, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_68 :
    b5bl_04bb_odBoxOk 4
      ⟨1889, 1905, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_69 :
    b5bl_04bb_odBoxOk 4
      ⟨1905, 1921, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_70 :
    b5bl_04bb_odBoxOk 4
      ⟨1921, 1937, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_71 :
    b5bl_04bb_odBoxOk 4
      ⟨1937, 1953, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_72 :
    b5bl_04bb_odBoxOk 4
      ⟨1953, 1969, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_73 :
    b5bl_04bb_odBoxOk 4
      ⟨1969, 1985, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_74 :
    b5bl_04bb_odBoxOk 4
      ⟨1985, 2001, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_75 :
    b5bl_04bb_odBoxOk 4
      ⟨2001, 2017, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_76 :
    b5bl_04bb_odBoxOk 4
      ⟨2017, 2049, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_77 :
    b5bl_04bb_odBoxOk 4
      ⟨2049, 2081, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_78 :
    b5bl_04bb_odBoxOk 4
      ⟨2081, 2113, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_79 :
    b5bl_04bb_odBoxOk 4
      ⟨2113, 2145, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_80 :
    b5bl_04bb_odBoxOk 4
      ⟨2145, 2177, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_81 :
    b5bl_04bb_odBoxOk 4
      ⟨2177, 2209, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_82 :
    b5bl_04bb_odBoxOk 4
      ⟨2209, 2241, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_83 :
    b5bl_04bb_odBoxOk 4
      ⟨2241, 2273, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_84 :
    b5bl_04bb_odBoxOk 4
      ⟨2273, 2305, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_85 :
    b5bl_04bb_odBoxOk 4
      ⟨2305, 2321, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_86 :
    b5bl_04bb_odBoxOk 4
      ⟨2321, 2337, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_87 :
    b5bl_04bb_odBoxOk 4
      ⟨2337, 2353, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_88 :
    b5bl_04bb_odBoxOk 4
      ⟨2353, 2369, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_89 :
    b5bl_04bb_odBoxOk 4
      ⟨2369, 2385, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_90 :
    b5bl_04bb_odBoxOk 4
      ⟨2385, 2401, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_91 :
    b5bl_04bb_odBoxOk 4
      ⟨2401, 2417, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_92 :
    b5bl_04bb_odBoxOk 4
      ⟨2417, 2433, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_93 :
    b5bl_04bb_odBoxOk 4
      ⟨2433, 2449, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_94 :
    b5bl_04bb_odBoxOk 4
      ⟨2449, 2465, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_95 :
    b5bl_04bb_odBoxOk 4
      ⟨2465, 2481, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_96 :
    b5bl_04bb_odBoxOk 4
      ⟨2481, 2497, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_97 :
    b5bl_04bb_odBoxOk 4
      ⟨2497, 2513, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_98 :
    b5bl_04bb_odBoxOk 4
      ⟨2513, 2529, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_99 :
    b5bl_04bb_odBoxOk 4
      ⟨2529, 2545, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_100 :
    b5bl_04bb_odBoxOk 4
      ⟨2545, 2561, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_101 :
    b5bl_04bb_odBoxOk 4
      ⟨2561, 2577, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_102 :
    b5bl_04bb_odBoxOk 4
      ⟨2577, 2593, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_103 :
    b5bl_04bb_odBoxOk 4
      ⟨2593, 2609, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_104 :
    b5bl_04bb_odBoxOk 4
      ⟨2609, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_105 :
    b5bl_04bb_odBoxOk 4
      ⟨2625, 2641, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_106 :
    b5bl_04bb_odBoxOk 4
      ⟨2641, 2673, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_107 :
    b5bl_04bb_odBoxOk 4
      ⟨2673, 2705, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_108 :
    b5bl_04bb_odBoxOk 4
      ⟨2705, 2737, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_109 :
    b5bl_04bb_odBoxOk 4
      ⟨2737, 2769, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_110 :
    b5bl_04bb_odBoxOk 4
      ⟨2769, 2801, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_111 :
    b5bl_04bb_odBoxOk 4
      ⟨2801, 2833, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_112 :
    b5bl_04bb_odBoxOk 4
      ⟨2833, 2865, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_113 :
    b5bl_04bb_odBoxOk 4
      ⟨2865, 2897, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_114 :
    b5bl_04bb_odBoxOk 4
      ⟨2897, 2929, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_115 :
    b5bl_04bb_odBoxOk 4
      ⟨2929, 2961, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_116 :
    b5bl_04bb_odBoxOk 4
      ⟨2961, 2993, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_117 :
    b5bl_04bb_odBoxOk 4
      ⟨2993, 3025, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_118 :
    b5bl_04bb_odBoxOk 4
      ⟨3025, 3057, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_119 :
    b5bl_04bb_odBoxOk 4
      ⟨3057, 3089, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_120 :
    b5bl_04bb_odBoxOk 4
      ⟨3089, 3121, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_121 :
    b5bl_04bb_odBoxOk 4
      ⟨3121, 3153, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_122 :
    b5bl_04bb_odBoxOk 4
      ⟨3153, 3185, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_123 :
    b5bl_04bb_odBoxOk 4
      ⟨3185, 3217, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_124 :
    b5bl_04bb_odBoxOk 4
      ⟨3217, 3249, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_125 :
    b5bl_04bb_odBoxOk 4
      ⟨3249, 3281, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_126 :
    b5bl_04bb_odBoxOk 4
      ⟨3281, 3313, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_127 :
    b5bl_04bb_odBoxOk 4
      ⟨3313, 3377, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_128 :
    b5bl_04bb_odBoxOk 4
      ⟨3377, 3441, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_129 :
    b5bl_04bb_odBoxOk 4
      ⟨3441, 3505, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_130 :
    b5bl_04bb_odBoxOk 4
      ⟨3505, 3569, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_131 :
    b5bl_04bb_odBoxOk 4
      ⟨3569, 3633, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_132 :
    b5bl_04bb_odBoxOk 4
      ⟨3633, 3697, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_133 :
    b5bl_04bb_odBoxOk 4
      ⟨3697, 3761, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_134 :
    b5bl_04bb_odBoxOk 4
      ⟨3761, 3825, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_135 :
    b5bl_04bb_odBoxOk 4
      ⟨3825, 3889, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_136 :
    b5bl_04bb_odBoxOk 4
      ⟨3889, 3953, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_137 :
    b5bl_04bb_odBoxOk 4
      ⟨3953, 4017, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_138 :
    b5bl_04bb_odBoxOk 4
      ⟨4017, 4081, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_139 :
    b5bl_04bb_odBoxOk 4
      ⟨4081, 4145, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_140 :
    b5bl_04bb_odBoxOk 4
      ⟨4145, 4209, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_141 :
    b5bl_04bb_odBoxOk 4
      ⟨4209, 4273, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_142 :
    b5bl_04bb_odBoxOk 4
      ⟨4273, 4337, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_143 :
    b5bl_04bb_odBoxOk 4
      ⟨4337, 4401, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_144 :
    b5bl_04bb_odBoxOk 4
      ⟨4401, 4529, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_145 :
    b5bl_04bb_odBoxOk 4
      ⟨4529, 4657, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_146 :
    b5bl_04bb_odBoxOk 4
      ⟨4657, 4785, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_147 :
    b5bl_04bb_odBoxOk 4
      ⟨4785, 4913, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_148 :
    b5bl_04bb_odBoxOk 4
      ⟨4913, 5041, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_149 :
    b5bl_04bb_odBoxOk 4
      ⟨5041, 5169, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_150 :
    b5bl_04bb_odBoxOk 4
      ⟨5169, 5297, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_151 :
    b5bl_04bb_odBoxOk 4
      ⟨5297, 5425, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_152 :
    b5bl_04bb_odBoxOk 4
      ⟨5425, 5553, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_153 :
    b5bl_04bb_odBoxOk 4
      ⟨5553, 5681, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_154 :
    b5bl_04bb_odBoxOk 4
      ⟨5681, 5809, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_155 :
    b5bl_04bb_odBoxOk 4
      ⟨5809, 5937, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_156 :
    b5bl_04bb_odBoxOk 4
      ⟨5937, 6065, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_157 :
    b5bl_04bb_odBoxOk 4
      ⟨6065, 6193, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_158 :
    b5bl_04bb_odBoxOk 4
      ⟨6193, 6321, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_159 :
    b5bl_04bb_odBoxOk 4
      ⟨6321, 6449, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_160 :
    b5bl_04bb_odBoxOk 4
      ⟨6449, 6577, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_161 :
    b5bl_04bb_odBoxOk 4
      ⟨6577, 6705, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_162 :
    b5bl_04bb_odBoxOk 4
      ⟨6705, 6961, 256, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_163 :
    b5bl_04bb_odBoxOk 4
      ⟨6961, 7217, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_164 :
    b5bl_04bb_odBoxOk 4
      ⟨7217, 7473, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_165 :
    b5bl_04bb_odBoxOk 4
      ⟨7473, 7729, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_166 :
    b5bl_04bb_odBoxOk 4
      ⟨7729, 7985, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_167 :
    b5bl_04bb_odBoxOk 4
      ⟨7985, 8241, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_168 :
    b5bl_04bb_odBoxOk 4
      ⟨8241, 8497, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_169 :
    b5bl_04bb_odBoxOk 4
      ⟨8497, 8753, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_170 :
    b5bl_04bb_odBoxOk 4
      ⟨8753, 9009, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_171 :
    b5bl_04bb_odBoxOk 4
      ⟨9009, 9265, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_172 :
    b5bl_04bb_odBoxOk 4
      ⟨9265, 9521, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_173 :
    b5bl_04bb_odBoxOk 4
      ⟨9521, 9777, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_174 :
    b5bl_04bb_odBoxOk 4
      ⟨9777, 10033, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_175 :
    b5bl_04bb_odBoxOk 4
      ⟨10033, 10289, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_176 :
    b5bl_04bb_odBoxOk 4
      ⟨10289, 10545, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_177 :
    b5bl_04bb_odBoxOk 4
      ⟨10545, 10801, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_178 :
    b5bl_04bb_odBoxOk 4
      ⟨10801, 11057, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_179 :
    b5bl_04bb_odBoxOk 4
      ⟨11057, 11569, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_180 :
    b5bl_04bb_odBoxOk 4
      ⟨23138, 23857, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_181 :
    b5bl_04bb_odBoxOk 4
      ⟨23857, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 4
      48 1
      1761 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 4
      48 1
      5 1 (b5bl_04bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_59 <|
  hr
private theorem b5bl_04bb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 4
      48 1
      3089 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 4
      48 1
      1761 256 (b5bl_04bb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_119 <|
  hr
private theorem b5bl_04bb_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 4
      48 1
      11569 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 4
      48 1
      3089 256 (b5bl_04bb_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_179 <|
  hr
private theorem b5bl_04bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 4
      48 1
      11569 256 b5bl_04bb_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od4_181 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_04bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 4
      48 1
      5 1 b5bl_04bb_od4_boxes = true :=
  b5bl_04bb_od4_ok_s0 <|
  b5bl_04bb_od4_ok_s1 <|
  b5bl_04bb_od4_ok_s2 <|
  b5bl_04bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
