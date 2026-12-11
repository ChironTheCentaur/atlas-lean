/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB06baCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.369375,1.370156]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9aab_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_06ba_od4_0 :
    m9aab_06ba_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_1 :
    m9aab_06ba_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_2 :
    m9aab_06ba_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_3 :
    m9aab_06ba_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_4 :
    m9aab_06ba_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_5 :
    m9aab_06ba_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_6 :
    m9aab_06ba_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_7 :
    m9aab_06ba_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_8 :
    m9aab_06ba_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_9 :
    m9aab_06ba_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_10 :
    m9aab_06ba_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_11 :
    m9aab_06ba_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_12 :
    m9aab_06ba_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_13 :
    m9aab_06ba_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_14 :
    m9aab_06ba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_15 :
    m9aab_06ba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_16 :
    m9aab_06ba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_17 :
    m9aab_06ba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_18 :
    m9aab_06ba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_19 :
    m9aab_06ba_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_20 :
    m9aab_06ba_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_21 :
    m9aab_06ba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_22 :
    m9aab_06ba_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_23 :
    m9aab_06ba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_24 :
    m9aab_06ba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_25 :
    m9aab_06ba_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_26 :
    m9aab_06ba_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_27 :
    m9aab_06ba_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_28 :
    m9aab_06ba_odBoxOk 4
      ⟨779, 780, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_29 :
    m9aab_06ba_odBoxOk 4
      ⟨1560, 1561, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_30 :
    m9aab_06ba_odBoxOk 4
      ⟨1561, 1562, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_31 :
    m9aab_06ba_odBoxOk 4
      ⟨1562, 1563, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_32 :
    m9aab_06ba_odBoxOk 4
      ⟨1563, 1564, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_33 :
    m9aab_06ba_odBoxOk 4
      ⟨1564, 1565, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_34 :
    m9aab_06ba_odBoxOk 4
      ⟨1565, 1566, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_35 :
    m9aab_06ba_odBoxOk 4
      ⟨1566, 1567, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_36 :
    m9aab_06ba_odBoxOk 4
      ⟨1567, 1569, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_37 :
    m9aab_06ba_odBoxOk 4
      ⟨1569, 1571, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_38 :
    m9aab_06ba_odBoxOk 4
      ⟨1571, 1573, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_39 :
    m9aab_06ba_odBoxOk 4
      ⟨1573, 1577, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_40 :
    m9aab_06ba_odBoxOk 4
      ⟨1577, 1581, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_41 :
    m9aab_06ba_odBoxOk 4
      ⟨1581, 1585, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_42 :
    m9aab_06ba_odBoxOk 4
      ⟨1585, 1589, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_43 :
    m9aab_06ba_odBoxOk 4
      ⟨1589, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_44 :
    m9aab_06ba_odBoxOk 4
      ⟨1593, 1601, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_45 :
    m9aab_06ba_odBoxOk 4
      ⟨1601, 1609, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_46 :
    m9aab_06ba_odBoxOk 4
      ⟨1609, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_47 :
    m9aab_06ba_odBoxOk 4
      ⟨1617, 1625, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_48 :
    m9aab_06ba_odBoxOk 4
      ⟨1625, 1633, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_49 :
    m9aab_06ba_odBoxOk 4
      ⟨1633, 1641, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_50 :
    m9aab_06ba_odBoxOk 4
      ⟨1641, 1649, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_51 :
    m9aab_06ba_odBoxOk 4
      ⟨1649, 1665, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_52 :
    m9aab_06ba_odBoxOk 4
      ⟨1665, 1681, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_53 :
    m9aab_06ba_odBoxOk 4
      ⟨1681, 1697, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_54 :
    m9aab_06ba_odBoxOk 4
      ⟨1697, 1713, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_55 :
    m9aab_06ba_odBoxOk 4
      ⟨1713, 1729, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_56 :
    m9aab_06ba_odBoxOk 4
      ⟨1729, 1745, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_57 :
    m9aab_06ba_odBoxOk 4
      ⟨1745, 1761, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_58 :
    m9aab_06ba_odBoxOk 4
      ⟨1761, 1777, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_59 :
    m9aab_06ba_odBoxOk 4
      ⟨1777, 1793, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_60 :
    m9aab_06ba_odBoxOk 4
      ⟨1793, 1809, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_61 :
    m9aab_06ba_odBoxOk 4
      ⟨1809, 1825, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_62 :
    m9aab_06ba_odBoxOk 4
      ⟨1825, 1841, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_63 :
    m9aab_06ba_odBoxOk 4
      ⟨1841, 1857, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_64 :
    m9aab_06ba_odBoxOk 4
      ⟨1857, 1873, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_65 :
    m9aab_06ba_odBoxOk 4
      ⟨1873, 1889, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_66 :
    m9aab_06ba_odBoxOk 4
      ⟨1889, 1905, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_67 :
    m9aab_06ba_odBoxOk 4
      ⟨1905, 1921, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_68 :
    m9aab_06ba_odBoxOk 4
      ⟨1921, 1953, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_69 :
    m9aab_06ba_odBoxOk 4
      ⟨1953, 1985, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_70 :
    m9aab_06ba_odBoxOk 4
      ⟨1985, 2017, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_71 :
    m9aab_06ba_odBoxOk 4
      ⟨2017, 2049, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_72 :
    m9aab_06ba_odBoxOk 4
      ⟨2049, 2081, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_73 :
    m9aab_06ba_odBoxOk 4
      ⟨2081, 2113, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_74 :
    m9aab_06ba_odBoxOk 4
      ⟨2113, 2145, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_75 :
    m9aab_06ba_odBoxOk 4
      ⟨2145, 2177, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_76 :
    m9aab_06ba_odBoxOk 4
      ⟨2177, 2209, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_77 :
    m9aab_06ba_odBoxOk 4
      ⟨2209, 2241, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_78 :
    m9aab_06ba_odBoxOk 4
      ⟨2241, 2273, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_79 :
    m9aab_06ba_odBoxOk 4
      ⟨2273, 2305, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_80 :
    m9aab_06ba_odBoxOk 4
      ⟨2305, 2337, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_81 :
    m9aab_06ba_odBoxOk 4
      ⟨2337, 2369, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_82 :
    m9aab_06ba_odBoxOk 4
      ⟨2369, 2385, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_83 :
    m9aab_06ba_odBoxOk 4
      ⟨2385, 2401, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_84 :
    m9aab_06ba_odBoxOk 4
      ⟨2401, 2417, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_85 :
    m9aab_06ba_odBoxOk 4
      ⟨2417, 2433, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_86 :
    m9aab_06ba_odBoxOk 4
      ⟨2433, 2449, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_87 :
    m9aab_06ba_odBoxOk 4
      ⟨2449, 2465, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_88 :
    m9aab_06ba_odBoxOk 4
      ⟨2465, 2481, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_89 :
    m9aab_06ba_odBoxOk 4
      ⟨2481, 2497, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_90 :
    m9aab_06ba_odBoxOk 4
      ⟨2497, 2513, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_91 :
    m9aab_06ba_odBoxOk 4
      ⟨2513, 2529, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_92 :
    m9aab_06ba_odBoxOk 4
      ⟨2529, 2545, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_93 :
    m9aab_06ba_odBoxOk 4
      ⟨2545, 2561, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_94 :
    m9aab_06ba_odBoxOk 4
      ⟨2561, 2577, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_95 :
    m9aab_06ba_odBoxOk 4
      ⟨2577, 2593, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_96 :
    m9aab_06ba_odBoxOk 4
      ⟨2593, 2609, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_97 :
    m9aab_06ba_odBoxOk 4
      ⟨2609, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_98 :
    m9aab_06ba_odBoxOk 4
      ⟨2625, 2641, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_99 :
    m9aab_06ba_odBoxOk 4
      ⟨2641, 2657, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_100 :
    m9aab_06ba_odBoxOk 4
      ⟨2657, 2673, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_101 :
    m9aab_06ba_odBoxOk 4
      ⟨2673, 2689, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_102 :
    m9aab_06ba_odBoxOk 4
      ⟨2689, 2705, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_103 :
    m9aab_06ba_odBoxOk 4
      ⟨2705, 2721, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_104 :
    m9aab_06ba_odBoxOk 4
      ⟨2721, 2737, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_105 :
    m9aab_06ba_odBoxOk 4
      ⟨2737, 2753, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_106 :
    m9aab_06ba_odBoxOk 4
      ⟨2753, 2785, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_107 :
    m9aab_06ba_odBoxOk 4
      ⟨2785, 2817, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_108 :
    m9aab_06ba_odBoxOk 4
      ⟨2817, 2849, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_109 :
    m9aab_06ba_odBoxOk 4
      ⟨2849, 2881, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_110 :
    m9aab_06ba_odBoxOk 4
      ⟨2881, 2913, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_111 :
    m9aab_06ba_odBoxOk 4
      ⟨2913, 2945, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_112 :
    m9aab_06ba_odBoxOk 4
      ⟨2945, 2977, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_113 :
    m9aab_06ba_odBoxOk 4
      ⟨2977, 3009, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_114 :
    m9aab_06ba_odBoxOk 4
      ⟨3009, 3041, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_115 :
    m9aab_06ba_odBoxOk 4
      ⟨3041, 3073, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_116 :
    m9aab_06ba_odBoxOk 4
      ⟨3073, 3105, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_117 :
    m9aab_06ba_odBoxOk 4
      ⟨3105, 3137, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_118 :
    m9aab_06ba_odBoxOk 4
      ⟨3137, 3169, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_119 :
    m9aab_06ba_odBoxOk 4
      ⟨3169, 3201, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_120 :
    m9aab_06ba_odBoxOk 4
      ⟨3201, 3233, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_121 :
    m9aab_06ba_odBoxOk 4
      ⟨3233, 3265, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_122 :
    m9aab_06ba_odBoxOk 4
      ⟨3265, 3297, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_123 :
    m9aab_06ba_odBoxOk 4
      ⟨3297, 3329, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_124 :
    m9aab_06ba_odBoxOk 4
      ⟨3329, 3361, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_125 :
    m9aab_06ba_odBoxOk 4
      ⟨3361, 3425, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_126 :
    m9aab_06ba_odBoxOk 4
      ⟨3425, 3489, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_127 :
    m9aab_06ba_odBoxOk 4
      ⟨3489, 3553, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_128 :
    m9aab_06ba_odBoxOk 4
      ⟨3553, 3617, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_129 :
    m9aab_06ba_odBoxOk 4
      ⟨3617, 3681, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_130 :
    m9aab_06ba_odBoxOk 4
      ⟨3681, 3745, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_131 :
    m9aab_06ba_odBoxOk 4
      ⟨3745, 3809, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_132 :
    m9aab_06ba_odBoxOk 4
      ⟨3809, 3873, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_133 :
    m9aab_06ba_odBoxOk 4
      ⟨3873, 3937, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_134 :
    m9aab_06ba_odBoxOk 4
      ⟨3937, 4001, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_135 :
    m9aab_06ba_odBoxOk 4
      ⟨4001, 4065, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_136 :
    m9aab_06ba_odBoxOk 4
      ⟨4065, 4129, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_137 :
    m9aab_06ba_odBoxOk 4
      ⟨4129, 4193, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_138 :
    m9aab_06ba_odBoxOk 4
      ⟨4193, 4257, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_139 :
    m9aab_06ba_odBoxOk 4
      ⟨4257, 4321, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_140 :
    m9aab_06ba_odBoxOk 4
      ⟨4321, 4385, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_141 :
    m9aab_06ba_odBoxOk 4
      ⟨4385, 4449, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_142 :
    m9aab_06ba_odBoxOk 4
      ⟨4449, 4577, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_143 :
    m9aab_06ba_odBoxOk 4
      ⟨4577, 4705, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_144 :
    m9aab_06ba_odBoxOk 4
      ⟨4705, 4833, 256, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_145 :
    m9aab_06ba_odBoxOk 4
      ⟨4833, 4961, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_146 :
    m9aab_06ba_odBoxOk 4
      ⟨4961, 5089, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_147 :
    m9aab_06ba_odBoxOk 4
      ⟨5089, 5217, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_148 :
    m9aab_06ba_odBoxOk 4
      ⟨5217, 5345, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_149 :
    m9aab_06ba_odBoxOk 4
      ⟨5345, 5473, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_150 :
    m9aab_06ba_odBoxOk 4
      ⟨5473, 5601, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_151 :
    m9aab_06ba_odBoxOk 4
      ⟨5601, 5729, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_152 :
    m9aab_06ba_odBoxOk 4
      ⟨5729, 5857, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_153 :
    m9aab_06ba_odBoxOk 4
      ⟨5857, 5985, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_154 :
    m9aab_06ba_odBoxOk 4
      ⟨5985, 6113, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_155 :
    m9aab_06ba_odBoxOk 4
      ⟨6113, 6241, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_156 :
    m9aab_06ba_odBoxOk 4
      ⟨6241, 6369, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_157 :
    m9aab_06ba_odBoxOk 4
      ⟨6369, 6497, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_158 :
    m9aab_06ba_odBoxOk 4
      ⟨6497, 6625, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_159 :
    m9aab_06ba_odBoxOk 4
      ⟨6625, 6753, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_160 :
    m9aab_06ba_odBoxOk 4
      ⟨6753, 7009, 256, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_161 :
    m9aab_06ba_odBoxOk 4
      ⟨7009, 7265, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_162 :
    m9aab_06ba_odBoxOk 4
      ⟨7265, 7521, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_163 :
    m9aab_06ba_odBoxOk 4
      ⟨7521, 7777, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_164 :
    m9aab_06ba_odBoxOk 4
      ⟨7777, 8033, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_165 :
    m9aab_06ba_odBoxOk 4
      ⟨8033, 8289, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_166 :
    m9aab_06ba_odBoxOk 4
      ⟨8289, 8545, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_167 :
    m9aab_06ba_odBoxOk 4
      ⟨8545, 8801, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_168 :
    m9aab_06ba_odBoxOk 4
      ⟨8801, 9057, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_169 :
    m9aab_06ba_odBoxOk 4
      ⟨9057, 9313, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_170 :
    m9aab_06ba_odBoxOk 4
      ⟨9313, 9569, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_171 :
    m9aab_06ba_odBoxOk 4
      ⟨9569, 9825, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_172 :
    m9aab_06ba_odBoxOk 4
      ⟨9825, 10081, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_173 :
    m9aab_06ba_odBoxOk 4
      ⟨10081, 10337, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_174 :
    m9aab_06ba_odBoxOk 4
      ⟨10337, 10593, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_175 :
    m9aab_06ba_odBoxOk 4
      ⟨10593, 10849, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_176 :
    m9aab_06ba_odBoxOk 4
      ⟨10849, 11105, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_177 :
    m9aab_06ba_odBoxOk 4
      ⟨11105, 11361, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_178 :
    m9aab_06ba_odBoxOk 4
      ⟨11361, 11873, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_179 :
    m9aab_06ba_odBoxOk 4
      ⟨11873, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_06ba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_06ba_pPos m9aab_06ba_pNeg m9aab_06ba_pPosCol m9aab_06ba_pNegCol
      16528 16544 43820 43845 32000 4
      48 1
      1793 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_06ba_pPos m9aab_06ba_pNeg m9aab_06ba_pPosCol m9aab_06ba_pNegCol
      16528 16544 43820 43845 32000 4
      48 1
      5 1 (m9aab_06ba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_59 <|
  hr
private theorem m9aab_06ba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_06ba_pPos m9aab_06ba_pNeg m9aab_06ba_pPosCol m9aab_06ba_pNegCol
      16528 16544 43820 43845 32000 4
      48 1
      3201 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_06ba_pPos m9aab_06ba_pNeg m9aab_06ba_pPosCol m9aab_06ba_pNegCol
      16528 16544 43820 43845 32000 4
      48 1
      1793 256 (m9aab_06ba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_119 <|
  hr
private theorem m9aab_06ba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_06ba_pPos m9aab_06ba_pNeg m9aab_06ba_pPosCol m9aab_06ba_pNegCol
      16528 16544 43820 43845 32000 4
      48 1
      3201 256 m9aab_06ba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_06ba_od4_179 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_06ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_06ba_pPos m9aab_06ba_pNeg m9aab_06ba_pPosCol m9aab_06ba_pNegCol
      16528 16544 43820 43845 32000 4
      48 1
      5 1 m9aab_06ba_od4_boxes = true :=
  m9aab_06ba_od4_ok_s0 <|
  m9aab_06ba_od4_ok_s1 <|
  m9aab_06ba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
