/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A30abaCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.515]x[1.26,1.26125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_30aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_30aba_od2_0 :
    m7a_30aba_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_1 :
    m7a_30aba_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_2 :
    m7a_30aba_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_3 :
    m7a_30aba_odBoxOk 2
      ⟨51, 52, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_4 :
    m7a_30aba_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_5 :
    m7a_30aba_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_6 :
    m7a_30aba_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_7 :
    m7a_30aba_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_8 :
    m7a_30aba_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_9 :
    m7a_30aba_odBoxOk 2
      ⟨217, 218, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_10 :
    m7a_30aba_odBoxOk 2
      ⟨218, 219, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_11 :
    m7a_30aba_odBoxOk 2
      ⟨438, 439, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_12 :
    m7a_30aba_odBoxOk 2
      ⟨439, 440, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_13 :
    m7a_30aba_odBoxOk 2
      ⟨440, 441, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_14 :
    m7a_30aba_odBoxOk 2
      ⟨882, 883, 256, 51, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_15 :
    m7a_30aba_odBoxOk 2
      ⟨883, 884, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_16 :
    m7a_30aba_odBoxOk 2
      ⟨884, 885, 256, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_17 :
    m7a_30aba_odBoxOk 2
      ⟨885, 886, 256, 51, 19, 5, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_18 :
    m7a_30aba_odBoxOk 2
      ⟨1772, 1773, 512, 51, 18, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_19 :
    m7a_30aba_odBoxOk 2
      ⟨1773, 1775, 512, 51, 18, 5, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_20 :
    m7a_30aba_odBoxOk 2
      ⟨1775, 1777, 512, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_21 :
    m7a_30aba_odBoxOk 2
      ⟨1777, 1781, 512, 45, 17, 5, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_22 :
    m7a_30aba_odBoxOk 2
      ⟨1781, 1785, 512, 45, 19, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_23 :
    m7a_30aba_odBoxOk 2
      ⟨1785, 1789, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_24 :
    m7a_30aba_odBoxOk 2
      ⟨1789, 1797, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_25 :
    m7a_30aba_odBoxOk 2
      ⟨1797, 1801, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_26 :
    m7a_30aba_odBoxOk 2
      ⟨1801, 1805, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_27 :
    m7a_30aba_odBoxOk 2
      ⟨1805, 1809, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_28 :
    m7a_30aba_odBoxOk 2
      ⟨1809, 1817, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_29 :
    m7a_30aba_odBoxOk 2
      ⟨1817, 1825, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_30 :
    m7a_30aba_odBoxOk 2
      ⟨1825, 1833, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_31 :
    m7a_30aba_odBoxOk 2
      ⟨1833, 1841, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_32 :
    m7a_30aba_odBoxOk 2
      ⟨1841, 1849, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_33 :
    m7a_30aba_odBoxOk 2
      ⟨1849, 1857, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_34 :
    m7a_30aba_odBoxOk 2
      ⟨1857, 1865, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_35 :
    m7a_30aba_odBoxOk 2
      ⟨1865, 1873, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_36 :
    m7a_30aba_odBoxOk 2
      ⟨1873, 1889, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_37 :
    m7a_30aba_odBoxOk 2
      ⟨1889, 1905, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_38 :
    m7a_30aba_odBoxOk 2
      ⟨1905, 1921, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_39 :
    m7a_30aba_odBoxOk 2
      ⟨1921, 1937, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_40 :
    m7a_30aba_odBoxOk 2
      ⟨1937, 1953, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_41 :
    m7a_30aba_odBoxOk 2
      ⟨1953, 1969, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_42 :
    m7a_30aba_odBoxOk 2
      ⟨1969, 1985, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_43 :
    m7a_30aba_odBoxOk 2
      ⟨1985, 2001, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_44 :
    m7a_30aba_odBoxOk 2
      ⟨2001, 2017, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_45 :
    m7a_30aba_odBoxOk 2
      ⟨2017, 2033, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_46 :
    m7a_30aba_odBoxOk 2
      ⟨2033, 2049, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_47 :
    m7a_30aba_odBoxOk 2
      ⟨2049, 2065, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_48 :
    m7a_30aba_odBoxOk 2
      ⟨2065, 2081, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_49 :
    m7a_30aba_odBoxOk 2
      ⟨2081, 2097, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_50 :
    m7a_30aba_odBoxOk 2
      ⟨2097, 2113, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_51 :
    m7a_30aba_odBoxOk 2
      ⟨2113, 2129, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_52 :
    m7a_30aba_odBoxOk 2
      ⟨2129, 2145, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_53 :
    m7a_30aba_odBoxOk 2
      ⟨2145, 2161, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_54 :
    m7a_30aba_odBoxOk 2
      ⟨2161, 2177, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_55 :
    m7a_30aba_odBoxOk 2
      ⟨2177, 2193, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_56 :
    m7a_30aba_odBoxOk 2
      ⟨2193, 2209, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_57 :
    m7a_30aba_odBoxOk 2
      ⟨2209, 2225, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_58 :
    m7a_30aba_odBoxOk 2
      ⟨2225, 2241, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_59 :
    m7a_30aba_odBoxOk 2
      ⟨2241, 2257, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_60 :
    m7a_30aba_odBoxOk 2
      ⟨2257, 2273, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_61 :
    m7a_30aba_odBoxOk 2
      ⟨2273, 2289, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_62 :
    m7a_30aba_odBoxOk 2
      ⟨2289, 2305, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_63 :
    m7a_30aba_odBoxOk 2
      ⟨2305, 2321, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_64 :
    m7a_30aba_odBoxOk 2
      ⟨2321, 2337, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_65 :
    m7a_30aba_odBoxOk 2
      ⟨2337, 2353, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_66 :
    m7a_30aba_odBoxOk 2
      ⟨2353, 2369, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_67 :
    m7a_30aba_odBoxOk 2
      ⟨2369, 2385, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_68 :
    m7a_30aba_odBoxOk 2
      ⟨2385, 2401, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_69 :
    m7a_30aba_odBoxOk 2
      ⟨2401, 2417, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_70 :
    m7a_30aba_odBoxOk 2
      ⟨2417, 2433, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_71 :
    m7a_30aba_odBoxOk 2
      ⟨2433, 2449, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_72 :
    m7a_30aba_odBoxOk 2
      ⟨2449, 2481, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_73 :
    m7a_30aba_odBoxOk 2
      ⟨2481, 2513, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_74 :
    m7a_30aba_odBoxOk 2
      ⟨2513, 2545, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_75 :
    m7a_30aba_odBoxOk 2
      ⟨2545, 2577, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_76 :
    m7a_30aba_odBoxOk 2
      ⟨2577, 2609, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_77 :
    m7a_30aba_odBoxOk 2
      ⟨2609, 2641, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_78 :
    m7a_30aba_odBoxOk 2
      ⟨2641, 2673, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_79 :
    m7a_30aba_odBoxOk 2
      ⟨2673, 2705, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_80 :
    m7a_30aba_odBoxOk 2
      ⟨2705, 2737, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_81 :
    m7a_30aba_odBoxOk 2
      ⟨2737, 2801, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_82 :
    m7a_30aba_odBoxOk 2
      ⟨2801, 2865, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_83 :
    m7a_30aba_odBoxOk 2
      ⟨2865, 2929, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_84 :
    m7a_30aba_odBoxOk 2
      ⟨2929, 2993, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_85 :
    m7a_30aba_odBoxOk 2
      ⟨2993, 3057, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_86 :
    m7a_30aba_odBoxOk 2
      ⟨3057, 3121, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_87 :
    m7a_30aba_odBoxOk 2
      ⟨3121, 3185, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_88 :
    m7a_30aba_odBoxOk 2
      ⟨3185, 3249, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_89 :
    m7a_30aba_odBoxOk 2
      ⟨3249, 3313, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_90 :
    m7a_30aba_odBoxOk 2
      ⟨3313, 3441, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_91 :
    m7a_30aba_odBoxOk 2
      ⟨3441, 3569, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_92 :
    m7a_30aba_odBoxOk 2
      ⟨3569, 3697, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_93 :
    m7a_30aba_odBoxOk 2
      ⟨3697, 3825, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_94 :
    m7a_30aba_odBoxOk 2
      ⟨3825, 3953, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_95 :
    m7a_30aba_odBoxOk 2
      ⟨3953, 4081, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_96 :
    m7a_30aba_odBoxOk 2
      ⟨4081, 4209, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_97 :
    m7a_30aba_odBoxOk 2
      ⟨4209, 4337, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_98 :
    m7a_30aba_odBoxOk 2
      ⟨4337, 4465, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_99 :
    m7a_30aba_odBoxOk 2
      ⟨4465, 4593, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_100 :
    m7a_30aba_odBoxOk 2
      ⟨4593, 4721, 512, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_101 :
    m7a_30aba_odBoxOk 2
      ⟨4721, 4849, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_102 :
    m7a_30aba_odBoxOk 2
      ⟨4849, 4977, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_103 :
    m7a_30aba_odBoxOk 2
      ⟨4977, 5233, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_104 :
    m7a_30aba_odBoxOk 2
      ⟨5233, 5489, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_105 :
    m7a_30aba_odBoxOk 2
      ⟨5489, 5745, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_106 :
    m7a_30aba_odBoxOk 2
      ⟨5745, 6001, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_107 :
    m7a_30aba_odBoxOk 2
      ⟨6001, 6257, 512, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_108 :
    m7a_30aba_odBoxOk 2
      ⟨6257, 6513, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_109 :
    m7a_30aba_odBoxOk 2
      ⟨6513, 6769, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_110 :
    m7a_30aba_odBoxOk 2
      ⟨6769, 7025, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_111 :
    m7a_30aba_odBoxOk 2
      ⟨7025, 7281, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_112 :
    m7a_30aba_odBoxOk 2
      ⟨7281, 7537, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_113 :
    m7a_30aba_odBoxOk 2
      ⟨7537, 7793, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_114 :
    m7a_30aba_odBoxOk 2
      ⟨7793, 8049, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_115 :
    m7a_30aba_odBoxOk 2
      ⟨8049, 8305, 512, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_116 :
    m7a_30aba_odBoxOk 2
      ⟨8305, 8817, 512, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_117 :
    m7a_30aba_odBoxOk 2
      ⟨8817, 9329, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_118 :
    m7a_30aba_odBoxOk 2
      ⟨9329, 9841, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_119 :
    m7a_30aba_odBoxOk 2
      ⟨9841, 10353, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_120 :
    m7a_30aba_odBoxOk 2
      ⟨10353, 10865, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_121 :
    m7a_30aba_odBoxOk 2
      ⟨10865, 11377, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_122 :
    m7a_30aba_odBoxOk 2
      ⟨11377, 11889, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_123 :
    m7a_30aba_odBoxOk 2
      ⟨11889, 12401, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_124 :
    m7a_30aba_odBoxOk 2
      ⟨12401, 12913, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_125 :
    m7a_30aba_odBoxOk 2
      ⟨12913, 13425, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_126 :
    m7a_30aba_odBoxOk 2
      ⟨13425, 13937, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_127 :
    m7a_30aba_odBoxOk 2
      ⟨13937, 14961, 512, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_128 :
    m7a_30aba_odBoxOk 2
      ⟨14961, 15985, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_129 :
    m7a_30aba_odBoxOk 2
      ⟨15985, 17009, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_130 :
    m7a_30aba_odBoxOk 2
      ⟨17009, 18033, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_131 :
    m7a_30aba_odBoxOk 2
      ⟨18033, 19057, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_132 :
    m7a_30aba_odBoxOk 2
      ⟨19057, 20081, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_133 :
    m7a_30aba_odBoxOk 2
      ⟨20081, 21105, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_134 :
    m7a_30aba_odBoxOk 2
      ⟨21105, 22129, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_135 :
    m7a_30aba_odBoxOk 2
      ⟨22129, 23153, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_136 :
    m7a_30aba_odBoxOk 2
      ⟨23153, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_30aba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_30aba_pPos m7a_30aba_pNeg m7a_30aba_pPosCol m7a_30aba_pNegCol
      2057 2060 5040 5045 4000 2
      48 1
      2257 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_30aba_pPos m7a_30aba_pNeg m7a_30aba_pPosCol m7a_30aba_pNegCol
      2057 2060 5040 5045 4000 2
      48 1
      3 1 (m7a_30aba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_59 <|
  hr
private theorem m7a_30aba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_30aba_pPos m7a_30aba_pNeg m7a_30aba_pPosCol m7a_30aba_pNegCol
      2057 2060 5040 5045 4000 2
      48 1
      10353 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_30aba_pPos m7a_30aba_pNeg m7a_30aba_pPosCol m7a_30aba_pNegCol
      2057 2060 5040 5045 4000 2
      48 1
      2257 512 (m7a_30aba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_119 <|
  hr
private theorem m7a_30aba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_30aba_pPos m7a_30aba_pNeg m7a_30aba_pPosCol m7a_30aba_pNegCol
      2057 2060 5040 5045 4000 2
      48 1
      10353 512 m7a_30aba_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_30aba_od2_136 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_30aba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_30aba_pPos m7a_30aba_pNeg m7a_30aba_pPosCol m7a_30aba_pNegCol
      2057 2060 5040 5045 4000 2
      48 1
      3 1 m7a_30aba_od2_boxes = true :=
  m7a_30aba_od2_ok_s0 <|
  m7a_30aba_od2_ok_s1 <|
  m7a_30aba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
