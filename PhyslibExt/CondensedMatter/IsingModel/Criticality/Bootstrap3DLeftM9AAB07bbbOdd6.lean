/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB07bbbCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.517]x[1.371719,1.3725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9aab_07bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_07bbb_od6_0 :
    m9aab_07bbb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_1 :
    m9aab_07bbb_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_2 :
    m9aab_07bbb_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_3 :
    m9aab_07bbb_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_4 :
    m9aab_07bbb_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_5 :
    m9aab_07bbb_odBoxOk 6
      ⟨117, 118, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_6 :
    m9aab_07bbb_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_7 :
    m9aab_07bbb_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_8 :
    m9aab_07bbb_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_9 :
    m9aab_07bbb_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_10 :
    m9aab_07bbb_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_11 :
    m9aab_07bbb_odBoxOk 6
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_12 :
    m9aab_07bbb_odBoxOk 6
      ⟨484, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_13 :
    m9aab_07bbb_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_14 :
    m9aab_07bbb_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_15 :
    m9aab_07bbb_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_16 :
    m9aab_07bbb_odBoxOk 6
      ⟨488, 489, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_17 :
    m9aab_07bbb_odBoxOk 6
      ⟨978, 979, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_18 :
    m9aab_07bbb_odBoxOk 6
      ⟨979, 980, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_19 :
    m9aab_07bbb_odBoxOk 6
      ⟨980, 981, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_20 :
    m9aab_07bbb_odBoxOk 6
      ⟨981, 982, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_21 :
    m9aab_07bbb_odBoxOk 6
      ⟨982, 983, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_22 :
    m9aab_07bbb_odBoxOk 6
      ⟨1966, 1967, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_23 :
    m9aab_07bbb_odBoxOk 6
      ⟨1967, 1968, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_24 :
    m9aab_07bbb_odBoxOk 6
      ⟨1968, 1969, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_25 :
    m9aab_07bbb_odBoxOk 6
      ⟨1969, 1970, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_26 :
    m9aab_07bbb_odBoxOk 6
      ⟨1970, 1971, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_27 :
    m9aab_07bbb_odBoxOk 6
      ⟨1971, 1972, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_28 :
    m9aab_07bbb_odBoxOk 6
      ⟨1972, 1973, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_29 :
    m9aab_07bbb_odBoxOk 6
      ⟨1973, 1975, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_30 :
    m9aab_07bbb_odBoxOk 6
      ⟨1975, 1977, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_31 :
    m9aab_07bbb_odBoxOk 6
      ⟨1977, 1979, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_32 :
    m9aab_07bbb_odBoxOk 6
      ⟨1979, 1981, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_33 :
    m9aab_07bbb_odBoxOk 6
      ⟨1981, 1985, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_34 :
    m9aab_07bbb_odBoxOk 6
      ⟨1985, 1989, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_35 :
    m9aab_07bbb_odBoxOk 6
      ⟨1989, 1993, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_36 :
    m9aab_07bbb_odBoxOk 6
      ⟨1993, 1997, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_37 :
    m9aab_07bbb_odBoxOk 6
      ⟨1997, 2001, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_38 :
    m9aab_07bbb_odBoxOk 6
      ⟨2001, 2009, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_39 :
    m9aab_07bbb_odBoxOk 6
      ⟨2009, 2017, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_40 :
    m9aab_07bbb_odBoxOk 6
      ⟨2017, 2025, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_41 :
    m9aab_07bbb_odBoxOk 6
      ⟨2025, 2033, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_42 :
    m9aab_07bbb_odBoxOk 6
      ⟨2033, 2041, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_43 :
    m9aab_07bbb_odBoxOk 6
      ⟨2041, 2049, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_44 :
    m9aab_07bbb_odBoxOk 6
      ⟨2049, 2057, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_45 :
    m9aab_07bbb_odBoxOk 6
      ⟨2057, 2065, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_46 :
    m9aab_07bbb_odBoxOk 6
      ⟨2065, 2081, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_47 :
    m9aab_07bbb_odBoxOk 6
      ⟨2081, 2097, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_48 :
    m9aab_07bbb_odBoxOk 6
      ⟨2097, 2113, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_49 :
    m9aab_07bbb_odBoxOk 6
      ⟨2113, 2129, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_50 :
    m9aab_07bbb_odBoxOk 6
      ⟨2129, 2145, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_51 :
    m9aab_07bbb_odBoxOk 6
      ⟨2145, 2161, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_52 :
    m9aab_07bbb_odBoxOk 6
      ⟨2161, 2177, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_53 :
    m9aab_07bbb_odBoxOk 6
      ⟨2177, 2193, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_54 :
    m9aab_07bbb_odBoxOk 6
      ⟨2193, 2209, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_55 :
    m9aab_07bbb_odBoxOk 6
      ⟨2209, 2225, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_56 :
    m9aab_07bbb_odBoxOk 6
      ⟨2225, 2241, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_57 :
    m9aab_07bbb_odBoxOk 6
      ⟨2241, 2257, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_58 :
    m9aab_07bbb_odBoxOk 6
      ⟨2257, 2273, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_59 :
    m9aab_07bbb_odBoxOk 6
      ⟨2273, 2289, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_60 :
    m9aab_07bbb_odBoxOk 6
      ⟨2289, 2305, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_61 :
    m9aab_07bbb_odBoxOk 6
      ⟨2305, 2321, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_62 :
    m9aab_07bbb_odBoxOk 6
      ⟨2321, 2337, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_63 :
    m9aab_07bbb_odBoxOk 6
      ⟨2337, 2353, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_64 :
    m9aab_07bbb_odBoxOk 6
      ⟨2353, 2369, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_65 :
    m9aab_07bbb_odBoxOk 6
      ⟨2369, 2385, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_66 :
    m9aab_07bbb_odBoxOk 6
      ⟨2385, 2401, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_67 :
    m9aab_07bbb_odBoxOk 6
      ⟨2401, 2417, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_68 :
    m9aab_07bbb_odBoxOk 6
      ⟨2417, 2433, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_69 :
    m9aab_07bbb_odBoxOk 6
      ⟨2433, 2449, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_70 :
    m9aab_07bbb_odBoxOk 6
      ⟨2449, 2465, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_71 :
    m9aab_07bbb_odBoxOk 6
      ⟨2465, 2481, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_72 :
    m9aab_07bbb_odBoxOk 6
      ⟨2481, 2497, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_73 :
    m9aab_07bbb_odBoxOk 6
      ⟨2497, 2513, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_74 :
    m9aab_07bbb_odBoxOk 6
      ⟨2513, 2529, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_75 :
    m9aab_07bbb_odBoxOk 6
      ⟨2529, 2545, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_76 :
    m9aab_07bbb_odBoxOk 6
      ⟨2545, 2561, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_77 :
    m9aab_07bbb_odBoxOk 6
      ⟨2561, 2577, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_78 :
    m9aab_07bbb_odBoxOk 6
      ⟨2577, 2593, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_79 :
    m9aab_07bbb_odBoxOk 6
      ⟨2593, 2609, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_80 :
    m9aab_07bbb_odBoxOk 6
      ⟨2609, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_81 :
    m9aab_07bbb_odBoxOk 6
      ⟨2625, 2641, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_82 :
    m9aab_07bbb_odBoxOk 6
      ⟨2641, 2657, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_83 :
    m9aab_07bbb_odBoxOk 6
      ⟨2657, 2673, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_84 :
    m9aab_07bbb_odBoxOk 6
      ⟨2673, 2689, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_85 :
    m9aab_07bbb_odBoxOk 6
      ⟨2689, 2705, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_86 :
    m9aab_07bbb_odBoxOk 6
      ⟨2705, 2721, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_87 :
    m9aab_07bbb_odBoxOk 6
      ⟨2721, 2737, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_88 :
    m9aab_07bbb_odBoxOk 6
      ⟨2737, 2753, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_89 :
    m9aab_07bbb_odBoxOk 6
      ⟨2753, 2769, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_90 :
    m9aab_07bbb_odBoxOk 6
      ⟨2769, 2785, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_91 :
    m9aab_07bbb_odBoxOk 6
      ⟨2785, 2801, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_92 :
    m9aab_07bbb_odBoxOk 6
      ⟨2801, 2817, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_93 :
    m9aab_07bbb_odBoxOk 6
      ⟨2817, 2833, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_94 :
    m9aab_07bbb_odBoxOk 6
      ⟨2833, 2849, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_95 :
    m9aab_07bbb_odBoxOk 6
      ⟨2849, 2865, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_96 :
    m9aab_07bbb_odBoxOk 6
      ⟨2865, 2881, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_97 :
    m9aab_07bbb_odBoxOk 6
      ⟨2881, 2897, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_98 :
    m9aab_07bbb_odBoxOk 6
      ⟨2897, 2913, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_99 :
    m9aab_07bbb_odBoxOk 6
      ⟨2913, 2929, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_100 :
    m9aab_07bbb_odBoxOk 6
      ⟨2929, 2945, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_101 :
    m9aab_07bbb_odBoxOk 6
      ⟨2945, 2961, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_102 :
    m9aab_07bbb_odBoxOk 6
      ⟨2961, 2977, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_103 :
    m9aab_07bbb_odBoxOk 6
      ⟨2977, 2993, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_104 :
    m9aab_07bbb_odBoxOk 6
      ⟨2993, 3009, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_105 :
    m9aab_07bbb_odBoxOk 6
      ⟨3009, 3025, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_106 :
    m9aab_07bbb_odBoxOk 6
      ⟨3025, 3041, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_107 :
    m9aab_07bbb_odBoxOk 6
      ⟨3041, 3057, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_108 :
    m9aab_07bbb_odBoxOk 6
      ⟨3057, 3073, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_109 :
    m9aab_07bbb_odBoxOk 6
      ⟨3073, 3089, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_110 :
    m9aab_07bbb_odBoxOk 6
      ⟨3089, 3105, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_111 :
    m9aab_07bbb_odBoxOk 6
      ⟨3105, 3121, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_112 :
    m9aab_07bbb_odBoxOk 6
      ⟨3121, 3137, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_113 :
    m9aab_07bbb_odBoxOk 6
      ⟨3137, 3153, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_114 :
    m9aab_07bbb_odBoxOk 6
      ⟨3153, 3169, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_115 :
    m9aab_07bbb_odBoxOk 6
      ⟨3169, 3185, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_116 :
    m9aab_07bbb_odBoxOk 6
      ⟨3185, 3201, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_117 :
    m9aab_07bbb_odBoxOk 6
      ⟨3201, 3217, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_118 :
    m9aab_07bbb_odBoxOk 6
      ⟨3217, 3233, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_119 :
    m9aab_07bbb_odBoxOk 6
      ⟨3233, 3249, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_120 :
    m9aab_07bbb_odBoxOk 6
      ⟨3249, 3265, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_121 :
    m9aab_07bbb_odBoxOk 6
      ⟨3265, 3297, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_122 :
    m9aab_07bbb_odBoxOk 6
      ⟨3297, 3329, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_123 :
    m9aab_07bbb_odBoxOk 6
      ⟨3329, 3361, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_124 :
    m9aab_07bbb_odBoxOk 6
      ⟨3361, 3393, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_125 :
    m9aab_07bbb_odBoxOk 6
      ⟨3393, 3425, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_126 :
    m9aab_07bbb_odBoxOk 6
      ⟨3425, 3457, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_127 :
    m9aab_07bbb_odBoxOk 6
      ⟨3457, 3489, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_128 :
    m9aab_07bbb_odBoxOk 6
      ⟨3489, 3521, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_129 :
    m9aab_07bbb_odBoxOk 6
      ⟨3521, 3553, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_130 :
    m9aab_07bbb_odBoxOk 6
      ⟨3553, 3585, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_131 :
    m9aab_07bbb_odBoxOk 6
      ⟨3585, 3617, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_132 :
    m9aab_07bbb_odBoxOk 6
      ⟨3617, 3649, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_133 :
    m9aab_07bbb_odBoxOk 6
      ⟨3649, 3681, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_134 :
    m9aab_07bbb_odBoxOk 6
      ⟨3681, 3713, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_135 :
    m9aab_07bbb_odBoxOk 6
      ⟨3713, 3777, 256, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_136 :
    m9aab_07bbb_odBoxOk 6
      ⟨3777, 3841, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_137 :
    m9aab_07bbb_odBoxOk 6
      ⟨3841, 3905, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_138 :
    m9aab_07bbb_odBoxOk 6
      ⟨3905, 3969, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_139 :
    m9aab_07bbb_odBoxOk 6
      ⟨3969, 4033, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_140 :
    m9aab_07bbb_odBoxOk 6
      ⟨4033, 4097, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_141 :
    m9aab_07bbb_odBoxOk 6
      ⟨4097, 4161, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_142 :
    m9aab_07bbb_odBoxOk 6
      ⟨4161, 4225, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_143 :
    m9aab_07bbb_odBoxOk 6
      ⟨4225, 4289, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_144 :
    m9aab_07bbb_odBoxOk 6
      ⟨4289, 4353, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_145 :
    m9aab_07bbb_odBoxOk 6
      ⟨4353, 4417, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_146 :
    m9aab_07bbb_odBoxOk 6
      ⟨4417, 4481, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_147 :
    m9aab_07bbb_odBoxOk 6
      ⟨4481, 4545, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_148 :
    m9aab_07bbb_odBoxOk 6
      ⟨4545, 4609, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_149 :
    m9aab_07bbb_odBoxOk 6
      ⟨4609, 4673, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_150 :
    m9aab_07bbb_odBoxOk 6
      ⟨4673, 4737, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_151 :
    m9aab_07bbb_odBoxOk 6
      ⟨4737, 4865, 256, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_152 :
    m9aab_07bbb_odBoxOk 6
      ⟨4865, 4993, 256, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_153 :
    m9aab_07bbb_odBoxOk 6
      ⟨4993, 5121, 256, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_154 :
    m9aab_07bbb_odBoxOk 6
      ⟨5121, 5249, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_155 :
    m9aab_07bbb_odBoxOk 6
      ⟨5249, 5377, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_156 :
    m9aab_07bbb_odBoxOk 6
      ⟨5377, 5505, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_157 :
    m9aab_07bbb_odBoxOk 6
      ⟨5505, 5633, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_158 :
    m9aab_07bbb_odBoxOk 6
      ⟨5633, 5761, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_159 :
    m9aab_07bbb_odBoxOk 6
      ⟨5761, 5889, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_160 :
    m9aab_07bbb_odBoxOk 6
      ⟨5889, 6017, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_161 :
    m9aab_07bbb_odBoxOk 6
      ⟨6017, 6145, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_162 :
    m9aab_07bbb_odBoxOk 6
      ⟨6145, 6273, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_163 :
    m9aab_07bbb_odBoxOk 6
      ⟨6273, 6401, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_164 :
    m9aab_07bbb_odBoxOk 6
      ⟨6401, 6529, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_165 :
    m9aab_07bbb_odBoxOk 6
      ⟨6529, 6657, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_166 :
    m9aab_07bbb_odBoxOk 6
      ⟨6657, 6785, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_167 :
    m9aab_07bbb_odBoxOk 6
      ⟨6785, 6913, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_168 :
    m9aab_07bbb_odBoxOk 6
      ⟨6913, 7169, 256, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_169 :
    m9aab_07bbb_odBoxOk 6
      ⟨7169, 7425, 256, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_170 :
    m9aab_07bbb_odBoxOk 6
      ⟨7425, 7681, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_171 :
    m9aab_07bbb_odBoxOk 6
      ⟨7681, 7937, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_172 :
    m9aab_07bbb_odBoxOk 6
      ⟨7937, 8193, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_173 :
    m9aab_07bbb_odBoxOk 6
      ⟨8193, 8449, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_174 :
    m9aab_07bbb_odBoxOk 6
      ⟨8449, 8705, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_175 :
    m9aab_07bbb_odBoxOk 6
      ⟨8705, 8961, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_176 :
    m9aab_07bbb_odBoxOk 6
      ⟨8961, 9217, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_177 :
    m9aab_07bbb_odBoxOk 6
      ⟨9217, 9473, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_178 :
    m9aab_07bbb_odBoxOk 6
      ⟨9473, 9729, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_179 :
    m9aab_07bbb_odBoxOk 6
      ⟨9729, 9985, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_180 :
    m9aab_07bbb_odBoxOk 6
      ⟨9985, 10241, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_181 :
    m9aab_07bbb_odBoxOk 6
      ⟨10241, 10497, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_182 :
    m9aab_07bbb_odBoxOk 6
      ⟨10497, 10753, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_183 :
    m9aab_07bbb_odBoxOk 6
      ⟨10753, 11009, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_184 :
    m9aab_07bbb_odBoxOk 6
      ⟨11009, 11265, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_185 :
    m9aab_07bbb_odBoxOk 6
      ⟨11265, 11521, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_186 :
    m9aab_07bbb_odBoxOk 6
      ⟨11521, 12033, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_187 :
    m9aab_07bbb_odBoxOk 6
      ⟨12033, 12288, 256, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 6
      48 1
      2289 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 6
      48 1
      7 1 (m9aab_07bbb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_59 <|
  hr
private theorem m9aab_07bbb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 6
      48 1
      3249 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 6
      48 1
      2289 256 (m9aab_07bbb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_119 <|
  hr
private theorem m9aab_07bbb_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 6
      48 1
      9985 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 6
      48 1
      3249 256 (m9aab_07bbb_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_179 <|
  hr
private theorem m9aab_07bbb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 6
      48 1
      9985 256 m9aab_07bbb_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07bbb_od6_187 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_07bbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 6
      48 1
      7 1 m9aab_07bbb_od6_boxes = true :=
  m9aab_07bbb_od6_ok_s0 <|
  m9aab_07bbb_od6_ok_s1 <|
  m9aab_07bbb_od6_ok_s2 <|
  m9aab_07bbb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
