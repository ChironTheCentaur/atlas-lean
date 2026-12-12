/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR01aCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.5184]x[1.376417,1.377125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5ar_01a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_01a_od4_0 :
    b5ar_01a_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_1 :
    b5ar_01a_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_2 :
    b5ar_01a_odBoxOk 4
      ⟨83, 84, 16, 43, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_3 :
    b5ar_01a_odBoxOk 4
      ⟨84, 85, 16, 43, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_4 :
    b5ar_01a_odBoxOk 4
      ⟨85, 86, 16, 43, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_5 :
    b5ar_01a_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_6 :
    b5ar_01a_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_7 :
    b5ar_01a_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_8 :
    b5ar_01a_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_9 :
    b5ar_01a_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_10 :
    b5ar_01a_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_11 :
    b5ar_01a_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_12 :
    b5ar_01a_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_13 :
    b5ar_01a_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_14 :
    b5ar_01a_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_15 :
    b5ar_01a_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_16 :
    b5ar_01a_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_17 :
    b5ar_01a_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_18 :
    b5ar_01a_odBoxOk 4
      ⟨384, 385, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_19 :
    b5ar_01a_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_20 :
    b5ar_01a_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_21 :
    b5ar_01a_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_22 :
    b5ar_01a_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_23 :
    b5ar_01a_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_24 :
    b5ar_01a_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_25 :
    b5ar_01a_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_26 :
    b5ar_01a_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_27 :
    b5ar_01a_odBoxOk 4
      ⟨783, 784, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_28 :
    b5ar_01a_odBoxOk 4
      ⟨1568, 1569, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_29 :
    b5ar_01a_odBoxOk 4
      ⟨1569, 1570, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_30 :
    b5ar_01a_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_31 :
    b5ar_01a_odBoxOk 4
      ⟨1571, 1572, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_32 :
    b5ar_01a_odBoxOk 4
      ⟨1572, 1573, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_33 :
    b5ar_01a_odBoxOk 4
      ⟨1573, 1575, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_34 :
    b5ar_01a_odBoxOk 4
      ⟨1575, 1577, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_35 :
    b5ar_01a_odBoxOk 4
      ⟨1577, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_36 :
    b5ar_01a_odBoxOk 4
      ⟨1579, 1581, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_37 :
    b5ar_01a_odBoxOk 4
      ⟨1581, 1585, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_38 :
    b5ar_01a_odBoxOk 4
      ⟨1585, 1589, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_39 :
    b5ar_01a_odBoxOk 4
      ⟨1589, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_40 :
    b5ar_01a_odBoxOk 4
      ⟨1593, 1597, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_41 :
    b5ar_01a_odBoxOk 4
      ⟨1597, 1601, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_42 :
    b5ar_01a_odBoxOk 4
      ⟨1601, 1609, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_43 :
    b5ar_01a_odBoxOk 4
      ⟨1609, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_44 :
    b5ar_01a_odBoxOk 4
      ⟨1617, 1625, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_45 :
    b5ar_01a_odBoxOk 4
      ⟨1625, 1633, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_46 :
    b5ar_01a_odBoxOk 4
      ⟨1633, 1641, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_47 :
    b5ar_01a_odBoxOk 4
      ⟨1641, 1649, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_48 :
    b5ar_01a_odBoxOk 4
      ⟨1649, 1657, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_49 :
    b5ar_01a_odBoxOk 4
      ⟨1657, 1665, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_50 :
    b5ar_01a_odBoxOk 4
      ⟨1665, 1681, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_51 :
    b5ar_01a_odBoxOk 4
      ⟨1681, 1697, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_52 :
    b5ar_01a_odBoxOk 4
      ⟨1697, 1713, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_53 :
    b5ar_01a_odBoxOk 4
      ⟨1713, 1729, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_54 :
    b5ar_01a_odBoxOk 4
      ⟨1729, 1745, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_55 :
    b5ar_01a_odBoxOk 4
      ⟨1745, 1761, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_56 :
    b5ar_01a_odBoxOk 4
      ⟨1761, 1777, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_57 :
    b5ar_01a_odBoxOk 4
      ⟨1777, 1793, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_58 :
    b5ar_01a_odBoxOk 4
      ⟨1793, 1809, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_59 :
    b5ar_01a_odBoxOk 4
      ⟨1809, 1825, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_60 :
    b5ar_01a_odBoxOk 4
      ⟨1825, 1841, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_61 :
    b5ar_01a_odBoxOk 4
      ⟨1841, 1857, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_62 :
    b5ar_01a_odBoxOk 4
      ⟨1857, 1873, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_63 :
    b5ar_01a_odBoxOk 4
      ⟨1873, 1889, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_64 :
    b5ar_01a_odBoxOk 4
      ⟨1889, 1905, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_65 :
    b5ar_01a_odBoxOk 4
      ⟨1905, 1921, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_66 :
    b5ar_01a_odBoxOk 4
      ⟨1921, 1937, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_67 :
    b5ar_01a_odBoxOk 4
      ⟨1937, 1953, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_68 :
    b5ar_01a_odBoxOk 4
      ⟨1953, 1969, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_69 :
    b5ar_01a_odBoxOk 4
      ⟨1969, 1985, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_70 :
    b5ar_01a_odBoxOk 4
      ⟨1985, 2017, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_71 :
    b5ar_01a_odBoxOk 4
      ⟨2017, 2049, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_72 :
    b5ar_01a_odBoxOk 4
      ⟨2049, 2081, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_73 :
    b5ar_01a_odBoxOk 4
      ⟨2081, 2113, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_74 :
    b5ar_01a_odBoxOk 4
      ⟨2113, 2145, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_75 :
    b5ar_01a_odBoxOk 4
      ⟨2145, 2177, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_76 :
    b5ar_01a_odBoxOk 4
      ⟨2177, 2209, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_77 :
    b5ar_01a_odBoxOk 4
      ⟨2209, 2241, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_78 :
    b5ar_01a_odBoxOk 4
      ⟨2241, 2273, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_79 :
    b5ar_01a_odBoxOk 4
      ⟨2273, 2305, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_80 :
    b5ar_01a_odBoxOk 4
      ⟨2305, 2337, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_81 :
    b5ar_01a_odBoxOk 4
      ⟨2337, 2369, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_82 :
    b5ar_01a_odBoxOk 4
      ⟨2369, 2401, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_83 :
    b5ar_01a_odBoxOk 4
      ⟨2401, 2433, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_84 :
    b5ar_01a_odBoxOk 4
      ⟨2433, 2465, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_85 :
    b5ar_01a_odBoxOk 4
      ⟨2465, 2497, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_86 :
    b5ar_01a_odBoxOk 4
      ⟨2497, 2529, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_87 :
    b5ar_01a_odBoxOk 4
      ⟨2529, 2561, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_88 :
    b5ar_01a_odBoxOk 4
      ⟨2561, 2593, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_89 :
    b5ar_01a_odBoxOk 4
      ⟨2593, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_90 :
    b5ar_01a_odBoxOk 4
      ⟨2625, 2657, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_91 :
    b5ar_01a_odBoxOk 4
      ⟨2657, 2689, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_92 :
    b5ar_01a_odBoxOk 4
      ⟨2689, 2721, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_93 :
    b5ar_01a_odBoxOk 4
      ⟨2721, 2753, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_94 :
    b5ar_01a_odBoxOk 4
      ⟨2753, 2785, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_95 :
    b5ar_01a_odBoxOk 4
      ⟨2785, 2817, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_96 :
    b5ar_01a_odBoxOk 4
      ⟨2817, 2849, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_97 :
    b5ar_01a_odBoxOk 4
      ⟨2849, 2881, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_98 :
    b5ar_01a_odBoxOk 4
      ⟨2881, 2913, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_99 :
    b5ar_01a_odBoxOk 4
      ⟨2913, 2945, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_100 :
    b5ar_01a_odBoxOk 4
      ⟨2945, 2977, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_101 :
    b5ar_01a_odBoxOk 4
      ⟨2977, 3009, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_102 :
    b5ar_01a_odBoxOk 4
      ⟨3009, 3041, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_103 :
    b5ar_01a_odBoxOk 4
      ⟨3041, 3073, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_104 :
    b5ar_01a_odBoxOk 4
      ⟨3073, 3105, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_105 :
    b5ar_01a_odBoxOk 4
      ⟨3105, 3137, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_106 :
    b5ar_01a_odBoxOk 4
      ⟨3137, 3169, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_107 :
    b5ar_01a_odBoxOk 4
      ⟨3169, 3201, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_108 :
    b5ar_01a_odBoxOk 4
      ⟨3201, 3233, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_109 :
    b5ar_01a_odBoxOk 4
      ⟨3233, 3265, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_110 :
    b5ar_01a_odBoxOk 4
      ⟨3265, 3329, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_111 :
    b5ar_01a_odBoxOk 4
      ⟨3329, 3393, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_112 :
    b5ar_01a_odBoxOk 4
      ⟨3393, 3457, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_113 :
    b5ar_01a_odBoxOk 4
      ⟨3457, 3521, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_114 :
    b5ar_01a_odBoxOk 4
      ⟨3521, 3585, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_115 :
    b5ar_01a_odBoxOk 4
      ⟨3585, 3649, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_116 :
    b5ar_01a_odBoxOk 4
      ⟨3649, 3713, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_117 :
    b5ar_01a_odBoxOk 4
      ⟨3713, 3777, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_118 :
    b5ar_01a_odBoxOk 4
      ⟨3777, 3841, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_119 :
    b5ar_01a_odBoxOk 4
      ⟨3841, 3905, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_120 :
    b5ar_01a_odBoxOk 4
      ⟨3905, 3969, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_121 :
    b5ar_01a_odBoxOk 4
      ⟨3969, 4033, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_122 :
    b5ar_01a_odBoxOk 4
      ⟨4033, 4097, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_123 :
    b5ar_01a_odBoxOk 4
      ⟨4097, 4161, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_124 :
    b5ar_01a_odBoxOk 4
      ⟨4161, 4225, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_125 :
    b5ar_01a_odBoxOk 4
      ⟨4225, 4289, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_126 :
    b5ar_01a_odBoxOk 4
      ⟨4289, 4353, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_127 :
    b5ar_01a_odBoxOk 4
      ⟨4353, 4417, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_128 :
    b5ar_01a_odBoxOk 4
      ⟨4417, 4545, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_129 :
    b5ar_01a_odBoxOk 4
      ⟨4545, 4673, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_130 :
    b5ar_01a_odBoxOk 4
      ⟨4673, 4801, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_131 :
    b5ar_01a_odBoxOk 4
      ⟨4801, 4929, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_132 :
    b5ar_01a_odBoxOk 4
      ⟨4929, 5057, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_133 :
    b5ar_01a_odBoxOk 4
      ⟨5057, 5185, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_134 :
    b5ar_01a_odBoxOk 4
      ⟨5185, 5313, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_135 :
    b5ar_01a_odBoxOk 4
      ⟨5313, 5441, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_136 :
    b5ar_01a_odBoxOk 4
      ⟨5441, 5569, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_137 :
    b5ar_01a_odBoxOk 4
      ⟨5569, 5697, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_138 :
    b5ar_01a_odBoxOk 4
      ⟨5697, 5825, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_139 :
    b5ar_01a_odBoxOk 4
      ⟨5825, 5953, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_140 :
    b5ar_01a_odBoxOk 4
      ⟨5953, 6081, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_141 :
    b5ar_01a_odBoxOk 4
      ⟨6081, 6209, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_142 :
    b5ar_01a_odBoxOk 4
      ⟨6209, 6337, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_143 :
    b5ar_01a_odBoxOk 4
      ⟨6337, 6465, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_144 :
    b5ar_01a_odBoxOk 4
      ⟨6465, 6593, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_145 :
    b5ar_01a_odBoxOk 4
      ⟨6593, 6849, 256, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_146 :
    b5ar_01a_odBoxOk 4
      ⟨6849, 7105, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_147 :
    b5ar_01a_odBoxOk 4
      ⟨7105, 7361, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_148 :
    b5ar_01a_odBoxOk 4
      ⟨7361, 7617, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_149 :
    b5ar_01a_odBoxOk 4
      ⟨7617, 7873, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_150 :
    b5ar_01a_odBoxOk 4
      ⟨7873, 8129, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_151 :
    b5ar_01a_odBoxOk 4
      ⟨8129, 8385, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_152 :
    b5ar_01a_odBoxOk 4
      ⟨8385, 8641, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_153 :
    b5ar_01a_odBoxOk 4
      ⟨8641, 8897, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_154 :
    b5ar_01a_odBoxOk 4
      ⟨8897, 9153, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_155 :
    b5ar_01a_odBoxOk 4
      ⟨9153, 9409, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_156 :
    b5ar_01a_odBoxOk 4
      ⟨9409, 9665, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_157 :
    b5ar_01a_odBoxOk 4
      ⟨9665, 9921, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_158 :
    b5ar_01a_odBoxOk 4
      ⟨9921, 10177, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_159 :
    b5ar_01a_odBoxOk 4
      ⟨10177, 10433, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_160 :
    b5ar_01a_odBoxOk 4
      ⟨10433, 10689, 256, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_161 :
    b5ar_01a_odBoxOk 4
      ⟨10689, 10945, 256, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_162 :
    b5ar_01a_odBoxOk 4
      ⟨10945, 11457, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_163 :
    b5ar_01a_odBoxOk 4
      ⟨22914, 23745, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_164 :
    b5ar_01a_odBoxOk 4
      ⟨23745, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_01a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_pPos b5ar_01a_pNeg b5ar_01a_pPosCol b5ar_01a_pNegCol
      62124 62208 165170 165255 120000 4
      48 1
      1825 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_pPos b5ar_01a_pNeg b5ar_01a_pPosCol b5ar_01a_pNegCol
      62124 62208 165170 165255 120000 4
      48 1
      5 1 (b5ar_01a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_59 <|
  hr
private theorem b5ar_01a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_pPos b5ar_01a_pNeg b5ar_01a_pPosCol b5ar_01a_pNegCol
      62124 62208 165170 165255 120000 4
      48 1
      3905 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_pPos b5ar_01a_pNeg b5ar_01a_pPosCol b5ar_01a_pNegCol
      62124 62208 165170 165255 120000 4
      48 1
      1825 256 (b5ar_01a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_119 <|
  hr
private theorem b5ar_01a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_pPos b5ar_01a_pNeg b5ar_01a_pPosCol b5ar_01a_pNegCol
      62124 62208 165170 165255 120000 4
      48 1
      3905 256 b5ar_01a_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_od4_164 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_01a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_pPos b5ar_01a_pNeg b5ar_01a_pPosCol b5ar_01a_pNegCol
      62124 62208 165170 165255 120000 4
      48 1
      5 1 b5ar_01a_od4_boxes = true :=
  b5ar_01a_od4_ok_s0 <|
  b5ar_01a_od4_ok_s1 <|
  b5ar_01a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
