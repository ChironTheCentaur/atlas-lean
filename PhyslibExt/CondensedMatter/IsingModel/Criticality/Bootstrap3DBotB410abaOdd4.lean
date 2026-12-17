/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410abaCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.5184]x[1.37,1.37125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b4_10aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10aba_od4_0 :
    b4_10aba_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_1 :
    b4_10aba_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_2 :
    b4_10aba_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_3 :
    b4_10aba_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_4 :
    b4_10aba_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_5 :
    b4_10aba_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_6 :
    b4_10aba_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_7 :
    b4_10aba_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_8 :
    b4_10aba_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_9 :
    b4_10aba_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_10 :
    b4_10aba_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_11 :
    b4_10aba_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_12 :
    b4_10aba_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_13 :
    b4_10aba_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_14 :
    b4_10aba_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_15 :
    b4_10aba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_16 :
    b4_10aba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_17 :
    b4_10aba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_18 :
    b4_10aba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_19 :
    b4_10aba_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_20 :
    b4_10aba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_21 :
    b4_10aba_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_22 :
    b4_10aba_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_23 :
    b4_10aba_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_24 :
    b4_10aba_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_25 :
    b4_10aba_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_26 :
    b4_10aba_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_27 :
    b4_10aba_odBoxOk 4
      ⟨781, 782, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_28 :
    b4_10aba_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_29 :
    b4_10aba_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_30 :
    b4_10aba_odBoxOk 4
      ⟨784, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_31 :
    b4_10aba_odBoxOk 4
      ⟨1570, 1571, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_32 :
    b4_10aba_odBoxOk 4
      ⟨1571, 1572, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_33 :
    b4_10aba_odBoxOk 4
      ⟨1572, 1573, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_34 :
    b4_10aba_odBoxOk 4
      ⟨1573, 1574, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_35 :
    b4_10aba_odBoxOk 4
      ⟨1574, 1575, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_36 :
    b4_10aba_odBoxOk 4
      ⟨1575, 1576, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_37 :
    b4_10aba_odBoxOk 4
      ⟨1576, 1577, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_38 :
    b4_10aba_odBoxOk 4
      ⟨1577, 1579, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_39 :
    b4_10aba_odBoxOk 4
      ⟨1579, 1581, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_40 :
    b4_10aba_odBoxOk 4
      ⟨1581, 1583, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_41 :
    b4_10aba_odBoxOk 4
      ⟨1583, 1585, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_42 :
    b4_10aba_odBoxOk 4
      ⟨1585, 1589, 256, 42, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_43 :
    b4_10aba_odBoxOk 4
      ⟨1589, 1593, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_44 :
    b4_10aba_odBoxOk 4
      ⟨1593, 1597, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_45 :
    b4_10aba_odBoxOk 4
      ⟨1597, 1601, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_46 :
    b4_10aba_odBoxOk 4
      ⟨1601, 1605, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_47 :
    b4_10aba_odBoxOk 4
      ⟨1605, 1609, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_48 :
    b4_10aba_odBoxOk 4
      ⟨1609, 1617, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_49 :
    b4_10aba_odBoxOk 4
      ⟨1617, 1625, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_50 :
    b4_10aba_odBoxOk 4
      ⟨1625, 1633, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_51 :
    b4_10aba_odBoxOk 4
      ⟨1633, 1641, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_52 :
    b4_10aba_odBoxOk 4
      ⟨1641, 1649, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_53 :
    b4_10aba_odBoxOk 4
      ⟨1649, 1657, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_54 :
    b4_10aba_odBoxOk 4
      ⟨1657, 1665, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_55 :
    b4_10aba_odBoxOk 4
      ⟨1665, 1673, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_56 :
    b4_10aba_odBoxOk 4
      ⟨1673, 1681, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_57 :
    b4_10aba_odBoxOk 4
      ⟨1681, 1697, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_58 :
    b4_10aba_odBoxOk 4
      ⟨1697, 1713, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_59 :
    b4_10aba_odBoxOk 4
      ⟨1713, 1729, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_60 :
    b4_10aba_odBoxOk 4
      ⟨1729, 1745, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_61 :
    b4_10aba_odBoxOk 4
      ⟨1745, 1761, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_62 :
    b4_10aba_odBoxOk 4
      ⟨1761, 1777, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_63 :
    b4_10aba_odBoxOk 4
      ⟨1777, 1793, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_64 :
    b4_10aba_odBoxOk 4
      ⟨1793, 1809, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_65 :
    b4_10aba_odBoxOk 4
      ⟨1809, 1825, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_66 :
    b4_10aba_odBoxOk 4
      ⟨1825, 1841, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_67 :
    b4_10aba_odBoxOk 4
      ⟨1841, 1857, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_68 :
    b4_10aba_odBoxOk 4
      ⟨1857, 1873, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_69 :
    b4_10aba_odBoxOk 4
      ⟨1873, 1889, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_70 :
    b4_10aba_odBoxOk 4
      ⟨1889, 1905, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_71 :
    b4_10aba_odBoxOk 4
      ⟨1905, 1921, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_72 :
    b4_10aba_odBoxOk 4
      ⟨1921, 1937, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_73 :
    b4_10aba_odBoxOk 4
      ⟨1937, 1953, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_74 :
    b4_10aba_odBoxOk 4
      ⟨1953, 1969, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_75 :
    b4_10aba_odBoxOk 4
      ⟨1969, 2001, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_76 :
    b4_10aba_odBoxOk 4
      ⟨2001, 2033, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_77 :
    b4_10aba_odBoxOk 4
      ⟨2033, 2065, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_78 :
    b4_10aba_odBoxOk 4
      ⟨2065, 2097, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_79 :
    b4_10aba_odBoxOk 4
      ⟨2097, 2129, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_80 :
    b4_10aba_odBoxOk 4
      ⟨2129, 2161, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_81 :
    b4_10aba_odBoxOk 4
      ⟨2161, 2193, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_82 :
    b4_10aba_odBoxOk 4
      ⟨2193, 2225, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_83 :
    b4_10aba_odBoxOk 4
      ⟨2225, 2257, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_84 :
    b4_10aba_odBoxOk 4
      ⟨2257, 2289, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_85 :
    b4_10aba_odBoxOk 4
      ⟨2289, 2321, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_86 :
    b4_10aba_odBoxOk 4
      ⟨2321, 2353, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_87 :
    b4_10aba_odBoxOk 4
      ⟨2353, 2385, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_88 :
    b4_10aba_odBoxOk 4
      ⟨2385, 2417, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_89 :
    b4_10aba_odBoxOk 4
      ⟨2417, 2449, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_90 :
    b4_10aba_odBoxOk 4
      ⟨2449, 2481, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_91 :
    b4_10aba_odBoxOk 4
      ⟨2481, 2513, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_92 :
    b4_10aba_odBoxOk 4
      ⟨2513, 2545, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_93 :
    b4_10aba_odBoxOk 4
      ⟨2545, 2577, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_94 :
    b4_10aba_odBoxOk 4
      ⟨2577, 2609, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_95 :
    b4_10aba_odBoxOk 4
      ⟨2609, 2641, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_96 :
    b4_10aba_odBoxOk 4
      ⟨2641, 2673, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_97 :
    b4_10aba_odBoxOk 4
      ⟨2673, 2705, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_98 :
    b4_10aba_odBoxOk 4
      ⟨2705, 2737, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_99 :
    b4_10aba_odBoxOk 4
      ⟨2737, 2769, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_100 :
    b4_10aba_odBoxOk 4
      ⟨2769, 2801, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_101 :
    b4_10aba_odBoxOk 4
      ⟨2801, 2833, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_102 :
    b4_10aba_odBoxOk 4
      ⟨2833, 2865, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_103 :
    b4_10aba_odBoxOk 4
      ⟨2865, 2897, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_104 :
    b4_10aba_odBoxOk 4
      ⟨2897, 2929, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_105 :
    b4_10aba_odBoxOk 4
      ⟨2929, 2961, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_106 :
    b4_10aba_odBoxOk 4
      ⟨2961, 2993, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_107 :
    b4_10aba_odBoxOk 4
      ⟨2993, 3025, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_108 :
    b4_10aba_odBoxOk 4
      ⟨3025, 3057, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_109 :
    b4_10aba_odBoxOk 4
      ⟨3057, 3089, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_110 :
    b4_10aba_odBoxOk 4
      ⟨3089, 3121, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_111 :
    b4_10aba_odBoxOk 4
      ⟨3121, 3153, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_112 :
    b4_10aba_odBoxOk 4
      ⟨3153, 3185, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_113 :
    b4_10aba_odBoxOk 4
      ⟨3185, 3217, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_114 :
    b4_10aba_odBoxOk 4
      ⟨3217, 3281, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_115 :
    b4_10aba_odBoxOk 4
      ⟨3281, 3345, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_116 :
    b4_10aba_odBoxOk 4
      ⟨3345, 3409, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_117 :
    b4_10aba_odBoxOk 4
      ⟨3409, 3473, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_118 :
    b4_10aba_odBoxOk 4
      ⟨3473, 3537, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_119 :
    b4_10aba_odBoxOk 4
      ⟨3537, 3601, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_120 :
    b4_10aba_odBoxOk 4
      ⟨3601, 3665, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_121 :
    b4_10aba_odBoxOk 4
      ⟨3665, 3729, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_122 :
    b4_10aba_odBoxOk 4
      ⟨3729, 3793, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_123 :
    b4_10aba_odBoxOk 4
      ⟨3793, 3857, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_124 :
    b4_10aba_odBoxOk 4
      ⟨3857, 3921, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_125 :
    b4_10aba_odBoxOk 4
      ⟨3921, 3985, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_126 :
    b4_10aba_odBoxOk 4
      ⟨3985, 4049, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_127 :
    b4_10aba_odBoxOk 4
      ⟨4049, 4113, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_128 :
    b4_10aba_odBoxOk 4
      ⟨4113, 4177, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_129 :
    b4_10aba_odBoxOk 4
      ⟨4177, 4241, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_130 :
    b4_10aba_odBoxOk 4
      ⟨4241, 4305, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_131 :
    b4_10aba_odBoxOk 4
      ⟨4305, 4433, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_132 :
    b4_10aba_odBoxOk 4
      ⟨4433, 4561, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_133 :
    b4_10aba_odBoxOk 4
      ⟨4561, 4689, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_134 :
    b4_10aba_odBoxOk 4
      ⟨4689, 4817, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_135 :
    b4_10aba_odBoxOk 4
      ⟨4817, 4945, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_136 :
    b4_10aba_odBoxOk 4
      ⟨4945, 5073, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_137 :
    b4_10aba_odBoxOk 4
      ⟨5073, 5201, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_138 :
    b4_10aba_odBoxOk 4
      ⟨5201, 5329, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_139 :
    b4_10aba_odBoxOk 4
      ⟨5329, 5457, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_140 :
    b4_10aba_odBoxOk 4
      ⟨5457, 5585, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_141 :
    b4_10aba_odBoxOk 4
      ⟨5585, 5713, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_142 :
    b4_10aba_odBoxOk 4
      ⟨5713, 5841, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_143 :
    b4_10aba_odBoxOk 4
      ⟨5841, 5969, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_144 :
    b4_10aba_odBoxOk 4
      ⟨5969, 6097, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_145 :
    b4_10aba_odBoxOk 4
      ⟨6097, 6225, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_146 :
    b4_10aba_odBoxOk 4
      ⟨6225, 6481, 256, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_147 :
    b4_10aba_odBoxOk 4
      ⟨6481, 6737, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_148 :
    b4_10aba_odBoxOk 4
      ⟨6737, 6993, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_149 :
    b4_10aba_odBoxOk 4
      ⟨6993, 7249, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_150 :
    b4_10aba_odBoxOk 4
      ⟨7249, 7505, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_151 :
    b4_10aba_odBoxOk 4
      ⟨7505, 7761, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_152 :
    b4_10aba_odBoxOk 4
      ⟨7761, 8017, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_153 :
    b4_10aba_odBoxOk 4
      ⟨8017, 8273, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_154 :
    b4_10aba_odBoxOk 4
      ⟨8273, 8529, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_155 :
    b4_10aba_odBoxOk 4
      ⟨8529, 8785, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_156 :
    b4_10aba_odBoxOk 4
      ⟨8785, 9041, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_157 :
    b4_10aba_odBoxOk 4
      ⟨9041, 9297, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_158 :
    b4_10aba_odBoxOk 4
      ⟨9297, 9553, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_159 :
    b4_10aba_odBoxOk 4
      ⟨9553, 9809, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_160 :
    b4_10aba_odBoxOk 4
      ⟨9809, 10321, 256, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_161 :
    b4_10aba_odBoxOk 4
      ⟨10321, 10833, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_162 :
    b4_10aba_odBoxOk 4
      ⟨10833, 11345, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_163 :
    b4_10aba_odBoxOk 4
      ⟨22690, 23633, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_164 :
    b4_10aba_odBoxOk 4
      ⟨23633, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10aba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aba_pPos b4_10aba_pNeg b4_10aba_pPosCol b4_10aba_pNegCol
      10354 10368 27400 27425 20000 4
      48 1
      1729 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aba_pPos b4_10aba_pNeg b4_10aba_pPosCol b4_10aba_pNegCol
      10354 10368 27400 27425 20000 4
      48 1
      5 1 (b4_10aba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_59 <|
  hr
private theorem b4_10aba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aba_pPos b4_10aba_pNeg b4_10aba_pPosCol b4_10aba_pNegCol
      10354 10368 27400 27425 20000 4
      48 1
      3601 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aba_pPos b4_10aba_pNeg b4_10aba_pPosCol b4_10aba_pNegCol
      10354 10368 27400 27425 20000 4
      48 1
      1729 256 (b4_10aba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_119 <|
  hr
private theorem b4_10aba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aba_pPos b4_10aba_pNeg b4_10aba_pPosCol b4_10aba_pNegCol
      10354 10368 27400 27425 20000 4
      48 1
      3601 256 b4_10aba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10aba_od4_164 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10aba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aba_pPos b4_10aba_pNeg b4_10aba_pPosCol b4_10aba_pNegCol
      10354 10368 27400 27425 20000 4
      48 1
      5 1 b4_10aba_od4_boxes = true :=
  b4_10aba_od4_ok_s0 <|
  b4_10aba_od4_ok_s1 <|
  b4_10aba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
