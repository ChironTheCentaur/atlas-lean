/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo06abbCore

/-!
# Mixed Odd Chunk 4 for `[0.51425,0.515]x[1.335938,1.336875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7bblo_06abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_06abb_od4_0 :
    m7bblo_06abb_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_1 :
    m7bblo_06abb_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_2 :
    m7bblo_06abb_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_3 :
    m7bblo_06abb_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_4 :
    m7bblo_06abb_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_5 :
    m7bblo_06abb_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_6 :
    m7bblo_06abb_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_7 :
    m7bblo_06abb_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_8 :
    m7bblo_06abb_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_9 :
    m7bblo_06abb_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_10 :
    m7bblo_06abb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_11 :
    m7bblo_06abb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_12 :
    m7bblo_06abb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_13 :
    m7bblo_06abb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_14 :
    m7bblo_06abb_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_15 :
    m7bblo_06abb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_16 :
    m7bblo_06abb_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_17 :
    m7bblo_06abb_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_18 :
    m7bblo_06abb_odBoxOk 4
      ⟨387, 388, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_19 :
    m7bblo_06abb_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_20 :
    m7bblo_06abb_odBoxOk 4
      ⟨777, 778, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_21 :
    m7bblo_06abb_odBoxOk 4
      ⟨1556, 1557, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_22 :
    m7bblo_06abb_odBoxOk 4
      ⟨1557, 1558, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_23 :
    m7bblo_06abb_odBoxOk 4
      ⟨1558, 1559, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_24 :
    m7bblo_06abb_odBoxOk 4
      ⟨1559, 1560, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_25 :
    m7bblo_06abb_odBoxOk 4
      ⟨1560, 1561, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_26 :
    m7bblo_06abb_odBoxOk 4
      ⟨1561, 1563, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_27 :
    m7bblo_06abb_odBoxOk 4
      ⟨1563, 1565, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_28 :
    m7bblo_06abb_odBoxOk 4
      ⟨1565, 1569, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_29 :
    m7bblo_06abb_odBoxOk 4
      ⟨1569, 1573, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_30 :
    m7bblo_06abb_odBoxOk 4
      ⟨1573, 1577, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_31 :
    m7bblo_06abb_odBoxOk 4
      ⟨1577, 1585, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_32 :
    m7bblo_06abb_odBoxOk 4
      ⟨1585, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_33 :
    m7bblo_06abb_odBoxOk 4
      ⟨1593, 1601, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_34 :
    m7bblo_06abb_odBoxOk 4
      ⟨1601, 1609, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_35 :
    m7bblo_06abb_odBoxOk 4
      ⟨1609, 1617, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_36 :
    m7bblo_06abb_odBoxOk 4
      ⟨1617, 1633, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_37 :
    m7bblo_06abb_odBoxOk 4
      ⟨1633, 1649, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_38 :
    m7bblo_06abb_odBoxOk 4
      ⟨1649, 1665, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_39 :
    m7bblo_06abb_odBoxOk 4
      ⟨1665, 1681, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_40 :
    m7bblo_06abb_odBoxOk 4
      ⟨1681, 1697, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_41 :
    m7bblo_06abb_odBoxOk 4
      ⟨1697, 1713, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_42 :
    m7bblo_06abb_odBoxOk 4
      ⟨1713, 1729, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_43 :
    m7bblo_06abb_odBoxOk 4
      ⟨1729, 1761, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_44 :
    m7bblo_06abb_odBoxOk 4
      ⟨1761, 1793, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_45 :
    m7bblo_06abb_odBoxOk 4
      ⟨1793, 1825, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_46 :
    m7bblo_06abb_odBoxOk 4
      ⟨1825, 1857, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_47 :
    m7bblo_06abb_odBoxOk 4
      ⟨1857, 1889, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_48 :
    m7bblo_06abb_odBoxOk 4
      ⟨1889, 1921, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_49 :
    m7bblo_06abb_odBoxOk 4
      ⟨1921, 1953, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_50 :
    m7bblo_06abb_odBoxOk 4
      ⟨1953, 1985, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_51 :
    m7bblo_06abb_odBoxOk 4
      ⟨1985, 2017, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_52 :
    m7bblo_06abb_odBoxOk 4
      ⟨2017, 2049, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_53 :
    m7bblo_06abb_odBoxOk 4
      ⟨2049, 2081, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_54 :
    m7bblo_06abb_odBoxOk 4
      ⟨2081, 2113, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_55 :
    m7bblo_06abb_odBoxOk 4
      ⟨2113, 2145, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_56 :
    m7bblo_06abb_odBoxOk 4
      ⟨2145, 2177, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_57 :
    m7bblo_06abb_odBoxOk 4
      ⟨2177, 2209, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_58 :
    m7bblo_06abb_odBoxOk 4
      ⟨2209, 2241, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_59 :
    m7bblo_06abb_odBoxOk 4
      ⟨2241, 2273, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_60 :
    m7bblo_06abb_odBoxOk 4
      ⟨2273, 2305, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_61 :
    m7bblo_06abb_odBoxOk 4
      ⟨2305, 2337, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_62 :
    m7bblo_06abb_odBoxOk 4
      ⟨2337, 2369, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_63 :
    m7bblo_06abb_odBoxOk 4
      ⟨2369, 2401, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_64 :
    m7bblo_06abb_odBoxOk 4
      ⟨2401, 2433, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_65 :
    m7bblo_06abb_odBoxOk 4
      ⟨2433, 2465, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_66 :
    m7bblo_06abb_odBoxOk 4
      ⟨2465, 2497, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_67 :
    m7bblo_06abb_odBoxOk 4
      ⟨2497, 2529, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_68 :
    m7bblo_06abb_odBoxOk 4
      ⟨2529, 2561, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_69 :
    m7bblo_06abb_odBoxOk 4
      ⟨2561, 2593, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_70 :
    m7bblo_06abb_odBoxOk 4
      ⟨2593, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_71 :
    m7bblo_06abb_odBoxOk 4
      ⟨2625, 2657, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_72 :
    m7bblo_06abb_odBoxOk 4
      ⟨2657, 2689, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_73 :
    m7bblo_06abb_odBoxOk 4
      ⟨2689, 2721, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_74 :
    m7bblo_06abb_odBoxOk 4
      ⟨2721, 2753, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_75 :
    m7bblo_06abb_odBoxOk 4
      ⟨2753, 2785, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_76 :
    m7bblo_06abb_odBoxOk 4
      ⟨2785, 2817, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_77 :
    m7bblo_06abb_odBoxOk 4
      ⟨2817, 2849, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_78 :
    m7bblo_06abb_odBoxOk 4
      ⟨2849, 2881, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_79 :
    m7bblo_06abb_odBoxOk 4
      ⟨2881, 2913, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_80 :
    m7bblo_06abb_odBoxOk 4
      ⟨2913, 2945, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_81 :
    m7bblo_06abb_odBoxOk 4
      ⟨2945, 2977, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_82 :
    m7bblo_06abb_odBoxOk 4
      ⟨2977, 3041, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_83 :
    m7bblo_06abb_odBoxOk 4
      ⟨3041, 3105, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_84 :
    m7bblo_06abb_odBoxOk 4
      ⟨3105, 3169, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_85 :
    m7bblo_06abb_odBoxOk 4
      ⟨3169, 3233, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_86 :
    m7bblo_06abb_odBoxOk 4
      ⟨3233, 3297, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_87 :
    m7bblo_06abb_odBoxOk 4
      ⟨3297, 3361, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_88 :
    m7bblo_06abb_odBoxOk 4
      ⟨3361, 3425, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_89 :
    m7bblo_06abb_odBoxOk 4
      ⟨3425, 3489, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_90 :
    m7bblo_06abb_odBoxOk 4
      ⟨3489, 3553, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_91 :
    m7bblo_06abb_odBoxOk 4
      ⟨3553, 3617, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_92 :
    m7bblo_06abb_odBoxOk 4
      ⟨3617, 3681, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_93 :
    m7bblo_06abb_odBoxOk 4
      ⟨3681, 3745, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_94 :
    m7bblo_06abb_odBoxOk 4
      ⟨3745, 3809, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_95 :
    m7bblo_06abb_odBoxOk 4
      ⟨3809, 3937, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_96 :
    m7bblo_06abb_odBoxOk 4
      ⟨3937, 4065, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_97 :
    m7bblo_06abb_odBoxOk 4
      ⟨4065, 4193, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_98 :
    m7bblo_06abb_odBoxOk 4
      ⟨4193, 4321, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_99 :
    m7bblo_06abb_odBoxOk 4
      ⟨4321, 4449, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_100 :
    m7bblo_06abb_odBoxOk 4
      ⟨4449, 4577, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_101 :
    m7bblo_06abb_odBoxOk 4
      ⟨4577, 4705, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_102 :
    m7bblo_06abb_odBoxOk 4
      ⟨4705, 4833, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_103 :
    m7bblo_06abb_odBoxOk 4
      ⟨4833, 4961, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_104 :
    m7bblo_06abb_odBoxOk 4
      ⟨4961, 5089, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_105 :
    m7bblo_06abb_odBoxOk 4
      ⟨5089, 5217, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_106 :
    m7bblo_06abb_odBoxOk 4
      ⟨5217, 5473, 256, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_107 :
    m7bblo_06abb_odBoxOk 4
      ⟨5473, 5729, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_108 :
    m7bblo_06abb_odBoxOk 4
      ⟨5729, 5985, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_109 :
    m7bblo_06abb_odBoxOk 4
      ⟨5985, 6241, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_110 :
    m7bblo_06abb_odBoxOk 4
      ⟨6241, 6497, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_111 :
    m7bblo_06abb_odBoxOk 4
      ⟨6497, 6753, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_112 :
    m7bblo_06abb_odBoxOk 4
      ⟨6753, 7009, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_113 :
    m7bblo_06abb_odBoxOk 4
      ⟨7009, 7265, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_114 :
    m7bblo_06abb_odBoxOk 4
      ⟨7265, 7521, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_115 :
    m7bblo_06abb_odBoxOk 4
      ⟨7521, 7777, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_116 :
    m7bblo_06abb_odBoxOk 4
      ⟨7777, 8033, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_117 :
    m7bblo_06abb_odBoxOk 4
      ⟨8033, 8545, 256, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_118 :
    m7bblo_06abb_odBoxOk 4
      ⟨8545, 9057, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_119 :
    m7bblo_06abb_odBoxOk 4
      ⟨9057, 9569, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_120 :
    m7bblo_06abb_odBoxOk 4
      ⟨9569, 10081, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_121 :
    m7bblo_06abb_odBoxOk 4
      ⟨10081, 10593, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_122 :
    m7bblo_06abb_odBoxOk 4
      ⟨10593, 11105, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_123 :
    m7bblo_06abb_odBoxOk 4
      ⟨11105, 11617, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_124 :
    m7bblo_06abb_odBoxOk 4
      ⟨11617, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 4
      48 1
      2273 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 4
      48 1
      5 1 (m7bblo_06abb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_59 <|
  hr
private theorem m7bblo_06abb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 4
      48 1
      9569 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 4
      48 1
      2273 256 (m7bblo_06abb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_119 <|
  hr
private theorem m7bblo_06abb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 4
      48 1
      9569 256 m7bblo_06abb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od4_124 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_06abb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 4
      48 1
      5 1 m7bblo_06abb_od4_boxes = true :=
  m7bblo_06abb_od4_ok_s0 <|
  m7bblo_06abb_od4_ok_s1 <|
  m7bblo_06abb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
