/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B07Core

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.5184]x[1.39875,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6r3b_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3b_07_od4_0 :
    b6r3b_07_odBoxOk 4
      ⟨80, 81, 16, 43, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_1 :
    b6r3b_07_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_2 :
    b6r3b_07_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_3 :
    b6r3b_07_odBoxOk 4
      ⟨42, 43, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_4 :
    b6r3b_07_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_5 :
    b6r3b_07_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_6 :
    b6r3b_07_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_7 :
    b6r3b_07_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_8 :
    b6r3b_07_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_9 :
    b6r3b_07_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_10 :
    b6r3b_07_odBoxOk 4
      ⟨93, 94, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_11 :
    b6r3b_07_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_12 :
    b6r3b_07_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_13 :
    b6r3b_07_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_14 :
    b6r3b_07_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_15 :
    b6r3b_07_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_16 :
    b6r3b_07_odBoxOk 4
      ⟨193, 194, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_17 :
    b6r3b_07_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_18 :
    b6r3b_07_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_19 :
    b6r3b_07_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_20 :
    b6r3b_07_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_21 :
    b6r3b_07_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_22 :
    b6r3b_07_odBoxOk 4
      ⟨784, 785, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_23 :
    b6r3b_07_odBoxOk 4
      ⟨1570, 1571, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_24 :
    b6r3b_07_odBoxOk 4
      ⟨1571, 1572, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_25 :
    b6r3b_07_odBoxOk 4
      ⟨3144, 3145, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_26 :
    b6r3b_07_odBoxOk 4
      ⟨3145, 3146, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_27 :
    b6r3b_07_odBoxOk 4
      ⟨1573, 1574, 256, 48, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_28 :
    b6r3b_07_odBoxOk 4
      ⟨1574, 1575, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_29 :
    b6r3b_07_odBoxOk 4
      ⟨1575, 1577, 256, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_30 :
    b6r3b_07_odBoxOk 4
      ⟨1577, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_31 :
    b6r3b_07_odBoxOk 4
      ⟨1579, 1581, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_32 :
    b6r3b_07_odBoxOk 4
      ⟨1581, 1585, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_33 :
    b6r3b_07_odBoxOk 4
      ⟨1585, 1589, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_34 :
    b6r3b_07_odBoxOk 4
      ⟨1589, 1593, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_35 :
    b6r3b_07_odBoxOk 4
      ⟨1593, 1601, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_36 :
    b6r3b_07_odBoxOk 4
      ⟨1601, 1609, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_37 :
    b6r3b_07_odBoxOk 4
      ⟨1609, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_38 :
    b6r3b_07_odBoxOk 4
      ⟨1617, 1625, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_39 :
    b6r3b_07_odBoxOk 4
      ⟨1625, 1633, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_40 :
    b6r3b_07_odBoxOk 4
      ⟨1633, 1649, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_41 :
    b6r3b_07_odBoxOk 4
      ⟨1649, 1665, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_42 :
    b6r3b_07_odBoxOk 4
      ⟨1665, 1681, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_43 :
    b6r3b_07_odBoxOk 4
      ⟨1681, 1697, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_44 :
    b6r3b_07_odBoxOk 4
      ⟨1697, 1713, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_45 :
    b6r3b_07_odBoxOk 4
      ⟨1713, 1729, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_46 :
    b6r3b_07_odBoxOk 4
      ⟨1729, 1745, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_47 :
    b6r3b_07_odBoxOk 4
      ⟨1745, 1761, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_48 :
    b6r3b_07_odBoxOk 4
      ⟨1761, 1793, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_49 :
    b6r3b_07_odBoxOk 4
      ⟨1793, 1825, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_50 :
    b6r3b_07_odBoxOk 4
      ⟨1825, 1857, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_51 :
    b6r3b_07_odBoxOk 4
      ⟨1857, 1889, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_52 :
    b6r3b_07_odBoxOk 4
      ⟨1889, 1921, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_53 :
    b6r3b_07_odBoxOk 4
      ⟨1921, 1953, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_54 :
    b6r3b_07_odBoxOk 4
      ⟨1953, 1985, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_55 :
    b6r3b_07_odBoxOk 4
      ⟨1985, 2017, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_56 :
    b6r3b_07_odBoxOk 4
      ⟨2017, 2049, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_57 :
    b6r3b_07_odBoxOk 4
      ⟨2049, 2081, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_58 :
    b6r3b_07_odBoxOk 4
      ⟨2081, 2113, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_59 :
    b6r3b_07_odBoxOk 4
      ⟨2113, 2145, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_60 :
    b6r3b_07_odBoxOk 4
      ⟨2145, 2177, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_61 :
    b6r3b_07_odBoxOk 4
      ⟨2177, 2209, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_62 :
    b6r3b_07_odBoxOk 4
      ⟨2209, 2241, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_63 :
    b6r3b_07_odBoxOk 4
      ⟨2241, 2273, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_64 :
    b6r3b_07_odBoxOk 4
      ⟨2273, 2305, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_65 :
    b6r3b_07_odBoxOk 4
      ⟨2305, 2337, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_66 :
    b6r3b_07_odBoxOk 4
      ⟨2337, 2369, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_67 :
    b6r3b_07_odBoxOk 4
      ⟨2369, 2401, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_68 :
    b6r3b_07_odBoxOk 4
      ⟨2401, 2433, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_69 :
    b6r3b_07_odBoxOk 4
      ⟨2433, 2465, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_70 :
    b6r3b_07_odBoxOk 4
      ⟨2465, 2497, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_71 :
    b6r3b_07_odBoxOk 4
      ⟨2497, 2529, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_72 :
    b6r3b_07_odBoxOk 4
      ⟨2529, 2561, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_73 :
    b6r3b_07_odBoxOk 4
      ⟨2561, 2593, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_74 :
    b6r3b_07_odBoxOk 4
      ⟨2593, 2609, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_75 :
    b6r3b_07_odBoxOk 4
      ⟨2609, 2625, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_76 :
    b6r3b_07_odBoxOk 4
      ⟨2625, 2641, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_77 :
    b6r3b_07_odBoxOk 4
      ⟨2641, 2657, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_78 :
    b6r3b_07_odBoxOk 4
      ⟨2657, 2673, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_79 :
    b6r3b_07_odBoxOk 4
      ⟨2673, 2689, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_80 :
    b6r3b_07_odBoxOk 4
      ⟨2689, 2705, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_81 :
    b6r3b_07_odBoxOk 4
      ⟨2705, 2721, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_82 :
    b6r3b_07_odBoxOk 4
      ⟨2721, 2737, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_83 :
    b6r3b_07_odBoxOk 4
      ⟨2737, 2753, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_84 :
    b6r3b_07_odBoxOk 4
      ⟨2753, 2769, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_85 :
    b6r3b_07_odBoxOk 4
      ⟨2769, 2785, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_86 :
    b6r3b_07_odBoxOk 4
      ⟨2785, 2801, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_87 :
    b6r3b_07_odBoxOk 4
      ⟨2801, 2817, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_88 :
    b6r3b_07_odBoxOk 4
      ⟨2817, 2833, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_89 :
    b6r3b_07_odBoxOk 4
      ⟨2833, 2849, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_90 :
    b6r3b_07_odBoxOk 4
      ⟨2849, 2865, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_91 :
    b6r3b_07_odBoxOk 4
      ⟨2865, 2881, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_92 :
    b6r3b_07_odBoxOk 4
      ⟨2881, 2897, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_93 :
    b6r3b_07_odBoxOk 4
      ⟨2897, 2929, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_94 :
    b6r3b_07_odBoxOk 4
      ⟨2929, 2961, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_95 :
    b6r3b_07_odBoxOk 4
      ⟨2961, 2993, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_96 :
    b6r3b_07_odBoxOk 4
      ⟨2993, 3025, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_97 :
    b6r3b_07_odBoxOk 4
      ⟨3025, 3057, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_98 :
    b6r3b_07_odBoxOk 4
      ⟨3057, 3089, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_99 :
    b6r3b_07_odBoxOk 4
      ⟨3089, 3121, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_100 :
    b6r3b_07_odBoxOk 4
      ⟨3121, 3153, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_101 :
    b6r3b_07_odBoxOk 4
      ⟨3153, 3217, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_102 :
    b6r3b_07_odBoxOk 4
      ⟨3217, 3281, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_103 :
    b6r3b_07_odBoxOk 4
      ⟨3281, 3345, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_104 :
    b6r3b_07_odBoxOk 4
      ⟨3345, 3409, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_105 :
    b6r3b_07_odBoxOk 4
      ⟨3409, 3473, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_106 :
    b6r3b_07_odBoxOk 4
      ⟨3473, 3537, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_107 :
    b6r3b_07_odBoxOk 4
      ⟨3537, 3601, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_108 :
    b6r3b_07_odBoxOk 4
      ⟨3601, 3665, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_109 :
    b6r3b_07_odBoxOk 4
      ⟨3665, 3729, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_110 :
    b6r3b_07_odBoxOk 4
      ⟨3729, 3857, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_111 :
    b6r3b_07_odBoxOk 4
      ⟨3857, 3985, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_112 :
    b6r3b_07_odBoxOk 4
      ⟨3985, 4113, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_113 :
    b6r3b_07_odBoxOk 4
      ⟨4113, 4241, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_114 :
    b6r3b_07_odBoxOk 4
      ⟨4241, 4369, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_115 :
    b6r3b_07_odBoxOk 4
      ⟨4369, 4497, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_116 :
    b6r3b_07_odBoxOk 4
      ⟨4497, 4625, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_117 :
    b6r3b_07_odBoxOk 4
      ⟨4625, 4753, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_118 :
    b6r3b_07_odBoxOk 4
      ⟨4753, 4881, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_119 :
    b6r3b_07_odBoxOk 4
      ⟨4881, 5009, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_120 :
    b6r3b_07_odBoxOk 4
      ⟨5009, 5265, 256, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_121 :
    b6r3b_07_odBoxOk 4
      ⟨5265, 5521, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_122 :
    b6r3b_07_odBoxOk 4
      ⟨5521, 5777, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_123 :
    b6r3b_07_odBoxOk 4
      ⟨5777, 6033, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_124 :
    b6r3b_07_odBoxOk 4
      ⟨6033, 6289, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_125 :
    b6r3b_07_odBoxOk 4
      ⟨6289, 6545, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_126 :
    b6r3b_07_odBoxOk 4
      ⟨6545, 6801, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_127 :
    b6r3b_07_odBoxOk 4
      ⟨6801, 7057, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_128 :
    b6r3b_07_odBoxOk 4
      ⟨7057, 7313, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_129 :
    b6r3b_07_odBoxOk 4
      ⟨7313, 7569, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_130 :
    b6r3b_07_odBoxOk 4
      ⟨7569, 8081, 256, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_131 :
    b6r3b_07_odBoxOk 4
      ⟨8081, 8593, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_132 :
    b6r3b_07_odBoxOk 4
      ⟨8593, 9105, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_133 :
    b6r3b_07_odBoxOk 4
      ⟨9105, 9617, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_134 :
    b6r3b_07_odBoxOk 4
      ⟨9617, 10129, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_135 :
    b6r3b_07_odBoxOk 4
      ⟨10129, 10641, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_136 :
    b6r3b_07_odBoxOk 4
      ⟨10641, 11153, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_137 :
    b6r3b_07_odBoxOk 4
      ⟨11153, 11665, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_138 :
    b6r3b_07_odBoxOk 4
      ⟨11665, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_07_pPos b6r3b_07_pNeg b6r3b_07_pPosCol b6r3b_07_pNegCol
      10361 10368 27975 27980 20000 4
      48 1
      2145 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_07_pPos b6r3b_07_pNeg b6r3b_07_pPosCol b6r3b_07_pNegCol
      10361 10368 27975 27980 20000 4
      48 1
      5 1 (b6r3b_07_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_59 <|
  hr
private theorem b6r3b_07_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_07_pPos b6r3b_07_pNeg b6r3b_07_pPosCol b6r3b_07_pNegCol
      10361 10368 27975 27980 20000 4
      48 1
      5009 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_07_pPos b6r3b_07_pNeg b6r3b_07_pPosCol b6r3b_07_pNegCol
      10361 10368 27975 27980 20000 4
      48 1
      2145 256 (b6r3b_07_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_119 <|
  hr
private theorem b6r3b_07_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_07_pPos b6r3b_07_pNeg b6r3b_07_pPosCol b6r3b_07_pNegCol
      10361 10368 27975 27980 20000 4
      48 1
      5009 256 b6r3b_07_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_07_od4_138 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3b_07_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_07_pPos b6r3b_07_pNeg b6r3b_07_pPosCol b6r3b_07_pNegCol
      10361 10368 27975 27980 20000 4
      48 1
      5 1 b6r3b_07_od4_boxes = true :=
  b6r3b_07_od4_ok_s0 <|
  b6r3b_07_od4_ok_s1 <|
  b6r3b_07_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
