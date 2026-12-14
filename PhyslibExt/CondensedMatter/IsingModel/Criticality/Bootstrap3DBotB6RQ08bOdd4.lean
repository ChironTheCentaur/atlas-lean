/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ08bCore

/-!
# Mixed Odd Chunk 4 for `[0.517525,0.5177]x[1.3964,1.3966]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6rq_08b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_08b_od4_0 :
    b6rq_08b_odBoxOk 4
      ⟨160, 161, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_1 :
    b6rq_08b_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_2 :
    b6rq_08b_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_3 :
    b6rq_08b_odBoxOk 4
      ⟨165, 169, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_4 :
    b6rq_08b_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_5 :
    b6rq_08b_odBoxOk 4
      ⟨173, 177, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_6 :
    b6rq_08b_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_7 :
    b6rq_08b_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_8 :
    b6rq_08b_odBoxOk 4
      ⟨181, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_9 :
    b6rq_08b_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_10 :
    b6rq_08b_odBoxOk 4
      ⟨185, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_11 :
    b6rq_08b_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_12 :
    b6rq_08b_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_13 :
    b6rq_08b_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_14 :
    b6rq_08b_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_15 :
    b6rq_08b_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_16 :
    b6rq_08b_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_17 :
    b6rq_08b_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_18 :
    b6rq_08b_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_19 :
    b6rq_08b_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_20 :
    b6rq_08b_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_21 :
    b6rq_08b_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_22 :
    b6rq_08b_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_23 :
    b6rq_08b_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_24 :
    b6rq_08b_odBoxOk 4
      ⟨783, 784, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_25 :
    b6rq_08b_odBoxOk 4
      ⟨1568, 1569, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_26 :
    b6rq_08b_odBoxOk 4
      ⟨1569, 1570, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_27 :
    b6rq_08b_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_28 :
    b6rq_08b_odBoxOk 4
      ⟨1571, 1573, 256, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_29 :
    b6rq_08b_odBoxOk 4
      ⟨1573, 1575, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_30 :
    b6rq_08b_odBoxOk 4
      ⟨1575, 1577, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_31 :
    b6rq_08b_odBoxOk 4
      ⟨1577, 1581, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_32 :
    b6rq_08b_odBoxOk 4
      ⟨1581, 1585, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_33 :
    b6rq_08b_odBoxOk 4
      ⟨1585, 1589, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_34 :
    b6rq_08b_odBoxOk 4
      ⟨1589, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_35 :
    b6rq_08b_odBoxOk 4
      ⟨1593, 1601, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_36 :
    b6rq_08b_odBoxOk 4
      ⟨1601, 1609, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_37 :
    b6rq_08b_odBoxOk 4
      ⟨1609, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_38 :
    b6rq_08b_odBoxOk 4
      ⟨1617, 1625, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_39 :
    b6rq_08b_odBoxOk 4
      ⟨1625, 1633, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_40 :
    b6rq_08b_odBoxOk 4
      ⟨1633, 1649, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_41 :
    b6rq_08b_odBoxOk 4
      ⟨1649, 1665, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_42 :
    b6rq_08b_odBoxOk 4
      ⟨1665, 1681, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_43 :
    b6rq_08b_odBoxOk 4
      ⟨1681, 1697, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_44 :
    b6rq_08b_odBoxOk 4
      ⟨1697, 1713, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_45 :
    b6rq_08b_odBoxOk 4
      ⟨1713, 1729, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_46 :
    b6rq_08b_odBoxOk 4
      ⟨1729, 1745, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_47 :
    b6rq_08b_odBoxOk 4
      ⟨1745, 1761, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_48 :
    b6rq_08b_odBoxOk 4
      ⟨1761, 1793, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_49 :
    b6rq_08b_odBoxOk 4
      ⟨1793, 1825, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_50 :
    b6rq_08b_odBoxOk 4
      ⟨1825, 1857, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_51 :
    b6rq_08b_odBoxOk 4
      ⟨1857, 1889, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_52 :
    b6rq_08b_odBoxOk 4
      ⟨1889, 1921, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_53 :
    b6rq_08b_odBoxOk 4
      ⟨1921, 1953, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_54 :
    b6rq_08b_odBoxOk 4
      ⟨1953, 1985, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_55 :
    b6rq_08b_odBoxOk 4
      ⟨1985, 2017, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_56 :
    b6rq_08b_odBoxOk 4
      ⟨2017, 2049, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_57 :
    b6rq_08b_odBoxOk 4
      ⟨2049, 2081, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_58 :
    b6rq_08b_odBoxOk 4
      ⟨2081, 2113, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_59 :
    b6rq_08b_odBoxOk 4
      ⟨2113, 2145, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_60 :
    b6rq_08b_odBoxOk 4
      ⟨2145, 2177, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_61 :
    b6rq_08b_odBoxOk 4
      ⟨2177, 2209, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_62 :
    b6rq_08b_odBoxOk 4
      ⟨2209, 2241, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_63 :
    b6rq_08b_odBoxOk 4
      ⟨2241, 2273, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_64 :
    b6rq_08b_odBoxOk 4
      ⟨2273, 2305, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_65 :
    b6rq_08b_odBoxOk 4
      ⟨2305, 2337, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_66 :
    b6rq_08b_odBoxOk 4
      ⟨2337, 2369, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_67 :
    b6rq_08b_odBoxOk 4
      ⟨2369, 2401, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_68 :
    b6rq_08b_odBoxOk 4
      ⟨2401, 2433, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_69 :
    b6rq_08b_odBoxOk 4
      ⟨2433, 2465, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_70 :
    b6rq_08b_odBoxOk 4
      ⟨2465, 2497, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_71 :
    b6rq_08b_odBoxOk 4
      ⟨2497, 2529, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_72 :
    b6rq_08b_odBoxOk 4
      ⟨2529, 2561, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_73 :
    b6rq_08b_odBoxOk 4
      ⟨2561, 2577, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_74 :
    b6rq_08b_odBoxOk 4
      ⟨2577, 2593, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_75 :
    b6rq_08b_odBoxOk 4
      ⟨2593, 2609, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_76 :
    b6rq_08b_odBoxOk 4
      ⟨2609, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_77 :
    b6rq_08b_odBoxOk 4
      ⟨2625, 2641, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_78 :
    b6rq_08b_odBoxOk 4
      ⟨2641, 2657, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_79 :
    b6rq_08b_odBoxOk 4
      ⟨2657, 2673, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_80 :
    b6rq_08b_odBoxOk 4
      ⟨2673, 2689, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_81 :
    b6rq_08b_odBoxOk 4
      ⟨2689, 2705, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_82 :
    b6rq_08b_odBoxOk 4
      ⟨2705, 2721, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_83 :
    b6rq_08b_odBoxOk 4
      ⟨2721, 2737, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_84 :
    b6rq_08b_odBoxOk 4
      ⟨2737, 2753, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_85 :
    b6rq_08b_odBoxOk 4
      ⟨2753, 2769, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_86 :
    b6rq_08b_odBoxOk 4
      ⟨2769, 2777, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_87 :
    b6rq_08b_odBoxOk 4
      ⟨2777, 2785, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_88 :
    b6rq_08b_odBoxOk 4
      ⟨2785, 2793, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_89 :
    b6rq_08b_odBoxOk 4
      ⟨2793, 2801, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_90 :
    b6rq_08b_odBoxOk 4
      ⟨2801, 2809, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_91 :
    b6rq_08b_odBoxOk 4
      ⟨2809, 2817, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_92 :
    b6rq_08b_odBoxOk 4
      ⟨2817, 2825, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_93 :
    b6rq_08b_odBoxOk 4
      ⟨2825, 2833, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_94 :
    b6rq_08b_odBoxOk 4
      ⟨2833, 2841, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_95 :
    b6rq_08b_odBoxOk 4
      ⟨2841, 2849, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_96 :
    b6rq_08b_odBoxOk 4
      ⟨2849, 2857, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_97 :
    b6rq_08b_odBoxOk 4
      ⟨2857, 2873, 256, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_98 :
    b6rq_08b_odBoxOk 4
      ⟨2873, 2889, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_99 :
    b6rq_08b_odBoxOk 4
      ⟨2889, 2905, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_100 :
    b6rq_08b_odBoxOk 4
      ⟨2905, 2921, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_101 :
    b6rq_08b_odBoxOk 4
      ⟨2921, 2937, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_102 :
    b6rq_08b_odBoxOk 4
      ⟨2937, 2953, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_103 :
    b6rq_08b_odBoxOk 4
      ⟨2953, 2969, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_104 :
    b6rq_08b_odBoxOk 4
      ⟨2969, 2985, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_105 :
    b6rq_08b_odBoxOk 4
      ⟨2985, 3001, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_106 :
    b6rq_08b_odBoxOk 4
      ⟨3001, 3017, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_107 :
    b6rq_08b_odBoxOk 4
      ⟨3017, 3049, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_108 :
    b6rq_08b_odBoxOk 4
      ⟨3049, 3081, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_109 :
    b6rq_08b_odBoxOk 4
      ⟨3081, 3113, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_110 :
    b6rq_08b_odBoxOk 4
      ⟨3113, 3145, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_111 :
    b6rq_08b_odBoxOk 4
      ⟨3145, 3177, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_112 :
    b6rq_08b_odBoxOk 4
      ⟨3177, 3209, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_113 :
    b6rq_08b_odBoxOk 4
      ⟨3209, 3241, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_114 :
    b6rq_08b_odBoxOk 4
      ⟨3241, 3273, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_115 :
    b6rq_08b_odBoxOk 4
      ⟨3273, 3305, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_116 :
    b6rq_08b_odBoxOk 4
      ⟨3305, 3337, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_117 :
    b6rq_08b_odBoxOk 4
      ⟨3337, 3369, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_118 :
    b6rq_08b_odBoxOk 4
      ⟨3369, 3433, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_119 :
    b6rq_08b_odBoxOk 4
      ⟨3433, 3497, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_120 :
    b6rq_08b_odBoxOk 4
      ⟨3497, 3561, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_121 :
    b6rq_08b_odBoxOk 4
      ⟨3561, 3625, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_122 :
    b6rq_08b_odBoxOk 4
      ⟨3625, 3689, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_123 :
    b6rq_08b_odBoxOk 4
      ⟨3689, 3753, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_124 :
    b6rq_08b_odBoxOk 4
      ⟨3753, 3817, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_125 :
    b6rq_08b_odBoxOk 4
      ⟨3817, 3881, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_126 :
    b6rq_08b_odBoxOk 4
      ⟨3881, 3945, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_127 :
    b6rq_08b_odBoxOk 4
      ⟨3945, 4009, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_128 :
    b6rq_08b_odBoxOk 4
      ⟨4009, 4073, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_129 :
    b6rq_08b_odBoxOk 4
      ⟨4073, 4137, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_130 :
    b6rq_08b_odBoxOk 4
      ⟨4137, 4265, 256, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_131 :
    b6rq_08b_odBoxOk 4
      ⟨4265, 4393, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_132 :
    b6rq_08b_odBoxOk 4
      ⟨4393, 4521, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_133 :
    b6rq_08b_odBoxOk 4
      ⟨4521, 4649, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_134 :
    b6rq_08b_odBoxOk 4
      ⟨4649, 4777, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_135 :
    b6rq_08b_odBoxOk 4
      ⟨4777, 4905, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_136 :
    b6rq_08b_odBoxOk 4
      ⟨4905, 5033, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_137 :
    b6rq_08b_odBoxOk 4
      ⟨5033, 5161, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_138 :
    b6rq_08b_odBoxOk 4
      ⟨5161, 5289, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_139 :
    b6rq_08b_odBoxOk 4
      ⟨5289, 5417, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_140 :
    b6rq_08b_odBoxOk 4
      ⟨5417, 5545, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_141 :
    b6rq_08b_odBoxOk 4
      ⟨5545, 5673, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_142 :
    b6rq_08b_odBoxOk 4
      ⟨5673, 5801, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_143 :
    b6rq_08b_odBoxOk 4
      ⟨5801, 5929, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_144 :
    b6rq_08b_odBoxOk 4
      ⟨5929, 6185, 256, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_145 :
    b6rq_08b_odBoxOk 4
      ⟨6185, 6441, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_146 :
    b6rq_08b_odBoxOk 4
      ⟨6441, 6697, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_147 :
    b6rq_08b_odBoxOk 4
      ⟨6697, 6953, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_148 :
    b6rq_08b_odBoxOk 4
      ⟨6953, 7209, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_149 :
    b6rq_08b_odBoxOk 4
      ⟨7209, 7465, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_150 :
    b6rq_08b_odBoxOk 4
      ⟨7465, 7721, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_151 :
    b6rq_08b_odBoxOk 4
      ⟨7721, 7977, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_152 :
    b6rq_08b_odBoxOk 4
      ⟨7977, 8233, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_153 :
    b6rq_08b_odBoxOk 4
      ⟨8233, 8489, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_154 :
    b6rq_08b_odBoxOk 4
      ⟨8489, 8745, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_155 :
    b6rq_08b_odBoxOk 4
      ⟨8745, 9001, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_156 :
    b6rq_08b_odBoxOk 4
      ⟨9001, 9257, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_157 :
    b6rq_08b_odBoxOk 4
      ⟨9257, 9513, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_158 :
    b6rq_08b_odBoxOk 4
      ⟨9513, 9769, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_159 :
    b6rq_08b_odBoxOk 4
      ⟨9769, 10281, 256, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_160 :
    b6rq_08b_odBoxOk 4
      ⟨10281, 10793, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_161 :
    b6rq_08b_odBoxOk 4
      ⟨10793, 11305, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_162 :
    b6rq_08b_odBoxOk 4
      ⟨22610, 23593, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_163 :
    b6rq_08b_odBoxOk 4
      ⟨23593, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08b_pPos b6rq_08b_pNeg b6rq_08b_pPosCol b6rq_08b_pNegCol
      20701 20708 55856 55864 40000 4
      48 1
      2145 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08b_pPos b6rq_08b_pNeg b6rq_08b_pPosCol b6rq_08b_pNegCol
      20701 20708 55856 55864 40000 4
      48 1
      5 1 (b6rq_08b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_59 <|
  hr
private theorem b6rq_08b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08b_pPos b6rq_08b_pNeg b6rq_08b_pPosCol b6rq_08b_pNegCol
      20701 20708 55856 55864 40000 4
      48 1
      3497 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08b_pPos b6rq_08b_pNeg b6rq_08b_pPosCol b6rq_08b_pNegCol
      20701 20708 55856 55864 40000 4
      48 1
      2145 256 (b6rq_08b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_119 <|
  hr
private theorem b6rq_08b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08b_pPos b6rq_08b_pNeg b6rq_08b_pPosCol b6rq_08b_pNegCol
      20701 20708 55856 55864 40000 4
      48 1
      3497 256 b6rq_08b_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od4_163 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_08b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08b_pPos b6rq_08b_pNeg b6rq_08b_pPosCol b6rq_08b_pNegCol
      20701 20708 55856 55864 40000 4
      48 1
      5 1 b6rq_08b_od4_boxes = true :=
  b6rq_08b_od4_ok_s0 <|
  b6rq_08b_od4_ok_s1 <|
  b6rq_08b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
