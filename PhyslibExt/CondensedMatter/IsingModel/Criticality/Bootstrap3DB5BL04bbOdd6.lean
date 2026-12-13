/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.383969,1.384437]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b5bl_04bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04bb_od6_0 :
    b5bl_04bb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_1 :
    b5bl_04bb_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_2 :
    b5bl_04bb_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_3 :
    b5bl_04bb_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_4 :
    b5bl_04bb_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_5 :
    b5bl_04bb_odBoxOk 6
      ⟨117, 118, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_6 :
    b5bl_04bb_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_7 :
    b5bl_04bb_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_8 :
    b5bl_04bb_odBoxOk 6
      ⟨238, 239, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_9 :
    b5bl_04bb_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_10 :
    b5bl_04bb_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_11 :
    b5bl_04bb_odBoxOk 6
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_12 :
    b5bl_04bb_odBoxOk 6
      ⟨484, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_13 :
    b5bl_04bb_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_14 :
    b5bl_04bb_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_15 :
    b5bl_04bb_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_16 :
    b5bl_04bb_odBoxOk 6
      ⟨488, 489, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_17 :
    b5bl_04bb_odBoxOk 6
      ⟨489, 490, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_18 :
    b5bl_04bb_odBoxOk 6
      ⟨980, 981, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_19 :
    b5bl_04bb_odBoxOk 6
      ⟨981, 982, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_20 :
    b5bl_04bb_odBoxOk 6
      ⟨982, 983, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_21 :
    b5bl_04bb_odBoxOk 6
      ⟨983, 984, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_22 :
    b5bl_04bb_odBoxOk 6
      ⟨984, 985, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_23 :
    b5bl_04bb_odBoxOk 6
      ⟨1970, 1971, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_24 :
    b5bl_04bb_odBoxOk 6
      ⟨1971, 1972, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_25 :
    b5bl_04bb_odBoxOk 6
      ⟨1972, 1973, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_26 :
    b5bl_04bb_odBoxOk 6
      ⟨1973, 1974, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_27 :
    b5bl_04bb_odBoxOk 6
      ⟨1974, 1975, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_28 :
    b5bl_04bb_odBoxOk 6
      ⟨1975, 1977, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_29 :
    b5bl_04bb_odBoxOk 6
      ⟨1977, 1979, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_30 :
    b5bl_04bb_odBoxOk 6
      ⟨1979, 1981, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_31 :
    b5bl_04bb_odBoxOk 6
      ⟨1981, 1983, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_32 :
    b5bl_04bb_odBoxOk 6
      ⟨1983, 1985, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_33 :
    b5bl_04bb_odBoxOk 6
      ⟨1985, 1989, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_34 :
    b5bl_04bb_odBoxOk 6
      ⟨1989, 1993, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_35 :
    b5bl_04bb_odBoxOk 6
      ⟨1993, 1997, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_36 :
    b5bl_04bb_odBoxOk 6
      ⟨1997, 2001, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_37 :
    b5bl_04bb_odBoxOk 6
      ⟨2001, 2005, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_38 :
    b5bl_04bb_odBoxOk 6
      ⟨2005, 2009, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_39 :
    b5bl_04bb_odBoxOk 6
      ⟨2009, 2017, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_40 :
    b5bl_04bb_odBoxOk 6
      ⟨2017, 2025, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_41 :
    b5bl_04bb_odBoxOk 6
      ⟨2025, 2033, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_42 :
    b5bl_04bb_odBoxOk 6
      ⟨2033, 2041, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_43 :
    b5bl_04bb_odBoxOk 6
      ⟨2041, 2049, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_44 :
    b5bl_04bb_odBoxOk 6
      ⟨2049, 2057, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_45 :
    b5bl_04bb_odBoxOk 6
      ⟨2057, 2065, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_46 :
    b5bl_04bb_odBoxOk 6
      ⟨2065, 2073, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_47 :
    b5bl_04bb_odBoxOk 6
      ⟨2073, 2081, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_48 :
    b5bl_04bb_odBoxOk 6
      ⟨2081, 2097, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_49 :
    b5bl_04bb_odBoxOk 6
      ⟨2097, 2113, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_50 :
    b5bl_04bb_odBoxOk 6
      ⟨2113, 2129, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_51 :
    b5bl_04bb_odBoxOk 6
      ⟨2129, 2145, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_52 :
    b5bl_04bb_odBoxOk 6
      ⟨2145, 2161, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_53 :
    b5bl_04bb_odBoxOk 6
      ⟨2161, 2177, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_54 :
    b5bl_04bb_odBoxOk 6
      ⟨2177, 2193, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_55 :
    b5bl_04bb_odBoxOk 6
      ⟨2193, 2209, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_56 :
    b5bl_04bb_odBoxOk 6
      ⟨2209, 2225, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_57 :
    b5bl_04bb_odBoxOk 6
      ⟨2225, 2241, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_58 :
    b5bl_04bb_odBoxOk 6
      ⟨2241, 2257, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_59 :
    b5bl_04bb_odBoxOk 6
      ⟨2257, 2273, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_60 :
    b5bl_04bb_odBoxOk 6
      ⟨2273, 2289, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_61 :
    b5bl_04bb_odBoxOk 6
      ⟨2289, 2305, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_62 :
    b5bl_04bb_odBoxOk 6
      ⟨2305, 2321, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_63 :
    b5bl_04bb_odBoxOk 6
      ⟨2321, 2337, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_64 :
    b5bl_04bb_odBoxOk 6
      ⟨2337, 2353, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_65 :
    b5bl_04bb_odBoxOk 6
      ⟨2353, 2369, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_66 :
    b5bl_04bb_odBoxOk 6
      ⟨2369, 2385, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_67 :
    b5bl_04bb_odBoxOk 6
      ⟨2385, 2401, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_68 :
    b5bl_04bb_odBoxOk 6
      ⟨2401, 2417, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_69 :
    b5bl_04bb_odBoxOk 6
      ⟨2417, 2433, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_70 :
    b5bl_04bb_odBoxOk 6
      ⟨2433, 2449, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_71 :
    b5bl_04bb_odBoxOk 6
      ⟨2449, 2465, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_72 :
    b5bl_04bb_odBoxOk 6
      ⟨2465, 2481, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_73 :
    b5bl_04bb_odBoxOk 6
      ⟨2481, 2497, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_74 :
    b5bl_04bb_odBoxOk 6
      ⟨2497, 2513, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_75 :
    b5bl_04bb_odBoxOk 6
      ⟨2513, 2529, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_76 :
    b5bl_04bb_odBoxOk 6
      ⟨2529, 2545, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_77 :
    b5bl_04bb_odBoxOk 6
      ⟨2545, 2561, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_78 :
    b5bl_04bb_odBoxOk 6
      ⟨2561, 2577, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_79 :
    b5bl_04bb_odBoxOk 6
      ⟨2577, 2593, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_80 :
    b5bl_04bb_odBoxOk 6
      ⟨2593, 2609, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_81 :
    b5bl_04bb_odBoxOk 6
      ⟨2609, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_82 :
    b5bl_04bb_odBoxOk 6
      ⟨2625, 2641, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_83 :
    b5bl_04bb_odBoxOk 6
      ⟨2641, 2657, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_84 :
    b5bl_04bb_odBoxOk 6
      ⟨2657, 2673, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_85 :
    b5bl_04bb_odBoxOk 6
      ⟨2673, 2689, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_86 :
    b5bl_04bb_odBoxOk 6
      ⟨2689, 2705, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_87 :
    b5bl_04bb_odBoxOk 6
      ⟨2705, 2721, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_88 :
    b5bl_04bb_odBoxOk 6
      ⟨2721, 2737, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_89 :
    b5bl_04bb_odBoxOk 6
      ⟨2737, 2753, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_90 :
    b5bl_04bb_odBoxOk 6
      ⟨2753, 2769, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_91 :
    b5bl_04bb_odBoxOk 6
      ⟨2769, 2785, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_92 :
    b5bl_04bb_odBoxOk 6
      ⟨2785, 2801, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_93 :
    b5bl_04bb_odBoxOk 6
      ⟨2801, 2817, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_94 :
    b5bl_04bb_odBoxOk 6
      ⟨2817, 2833, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_95 :
    b5bl_04bb_odBoxOk 6
      ⟨2833, 2849, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_96 :
    b5bl_04bb_odBoxOk 6
      ⟨2849, 2865, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_97 :
    b5bl_04bb_odBoxOk 6
      ⟨2865, 2881, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_98 :
    b5bl_04bb_odBoxOk 6
      ⟨2881, 2897, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_99 :
    b5bl_04bb_odBoxOk 6
      ⟨2897, 2913, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_100 :
    b5bl_04bb_odBoxOk 6
      ⟨2913, 2921, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_101 :
    b5bl_04bb_odBoxOk 6
      ⟨2921, 2929, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_102 :
    b5bl_04bb_odBoxOk 6
      ⟨2929, 2937, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_103 :
    b5bl_04bb_odBoxOk 6
      ⟨2937, 2945, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_104 :
    b5bl_04bb_odBoxOk 6
      ⟨2945, 2953, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_105 :
    b5bl_04bb_odBoxOk 6
      ⟨2953, 2961, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_106 :
    b5bl_04bb_odBoxOk 6
      ⟨2961, 2969, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_107 :
    b5bl_04bb_odBoxOk 6
      ⟨2969, 2977, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_108 :
    b5bl_04bb_odBoxOk 6
      ⟨2977, 2985, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_109 :
    b5bl_04bb_odBoxOk 6
      ⟨2985, 2993, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_110 :
    b5bl_04bb_odBoxOk 6
      ⟨2993, 3009, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_111 :
    b5bl_04bb_odBoxOk 6
      ⟨3009, 3025, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_112 :
    b5bl_04bb_odBoxOk 6
      ⟨3025, 3041, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_113 :
    b5bl_04bb_odBoxOk 6
      ⟨3041, 3057, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_114 :
    b5bl_04bb_odBoxOk 6
      ⟨3057, 3073, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_115 :
    b5bl_04bb_odBoxOk 6
      ⟨3073, 3089, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_116 :
    b5bl_04bb_odBoxOk 6
      ⟨3089, 3105, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_117 :
    b5bl_04bb_odBoxOk 6
      ⟨3105, 3121, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_118 :
    b5bl_04bb_odBoxOk 6
      ⟨3121, 3137, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_119 :
    b5bl_04bb_odBoxOk 6
      ⟨3137, 3153, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_120 :
    b5bl_04bb_odBoxOk 6
      ⟨3153, 3169, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_121 :
    b5bl_04bb_odBoxOk 6
      ⟨3169, 3185, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_122 :
    b5bl_04bb_odBoxOk 6
      ⟨3185, 3201, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_123 :
    b5bl_04bb_odBoxOk 6
      ⟨3201, 3217, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_124 :
    b5bl_04bb_odBoxOk 6
      ⟨3217, 3233, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_125 :
    b5bl_04bb_odBoxOk 6
      ⟨3233, 3249, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_126 :
    b5bl_04bb_odBoxOk 6
      ⟨3249, 3265, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_127 :
    b5bl_04bb_odBoxOk 6
      ⟨3265, 3297, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_128 :
    b5bl_04bb_odBoxOk 6
      ⟨3297, 3329, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_129 :
    b5bl_04bb_odBoxOk 6
      ⟨3329, 3361, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_130 :
    b5bl_04bb_odBoxOk 6
      ⟨3361, 3393, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_131 :
    b5bl_04bb_odBoxOk 6
      ⟨3393, 3425, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_132 :
    b5bl_04bb_odBoxOk 6
      ⟨3425, 3457, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_133 :
    b5bl_04bb_odBoxOk 6
      ⟨3457, 3489, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_134 :
    b5bl_04bb_odBoxOk 6
      ⟨3489, 3521, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_135 :
    b5bl_04bb_odBoxOk 6
      ⟨3521, 3553, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_136 :
    b5bl_04bb_odBoxOk 6
      ⟨3553, 3585, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_137 :
    b5bl_04bb_odBoxOk 6
      ⟨3585, 3617, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_138 :
    b5bl_04bb_odBoxOk 6
      ⟨3617, 3649, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_139 :
    b5bl_04bb_odBoxOk 6
      ⟨3649, 3681, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_140 :
    b5bl_04bb_odBoxOk 6
      ⟨3681, 3713, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_141 :
    b5bl_04bb_odBoxOk 6
      ⟨3713, 3745, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_142 :
    b5bl_04bb_odBoxOk 6
      ⟨3745, 3809, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_143 :
    b5bl_04bb_odBoxOk 6
      ⟨3809, 3873, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_144 :
    b5bl_04bb_odBoxOk 6
      ⟨3873, 3937, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_145 :
    b5bl_04bb_odBoxOk 6
      ⟨3937, 4001, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_146 :
    b5bl_04bb_odBoxOk 6
      ⟨4001, 4065, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_147 :
    b5bl_04bb_odBoxOk 6
      ⟨4065, 4129, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_148 :
    b5bl_04bb_odBoxOk 6
      ⟨4129, 4193, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_149 :
    b5bl_04bb_odBoxOk 6
      ⟨4193, 4257, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_150 :
    b5bl_04bb_odBoxOk 6
      ⟨4257, 4321, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_151 :
    b5bl_04bb_odBoxOk 6
      ⟨4321, 4385, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_152 :
    b5bl_04bb_odBoxOk 6
      ⟨4385, 4449, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_153 :
    b5bl_04bb_odBoxOk 6
      ⟨4449, 4513, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_154 :
    b5bl_04bb_odBoxOk 6
      ⟨4513, 4577, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_155 :
    b5bl_04bb_odBoxOk 6
      ⟨4577, 4641, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_156 :
    b5bl_04bb_odBoxOk 6
      ⟨4641, 4705, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_157 :
    b5bl_04bb_odBoxOk 6
      ⟨4705, 4769, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_158 :
    b5bl_04bb_odBoxOk 6
      ⟨4769, 4897, 256, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_159 :
    b5bl_04bb_odBoxOk 6
      ⟨4897, 5025, 256, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_160 :
    b5bl_04bb_odBoxOk 6
      ⟨5025, 5153, 256, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_161 :
    b5bl_04bb_odBoxOk 6
      ⟨5153, 5281, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_162 :
    b5bl_04bb_odBoxOk 6
      ⟨5281, 5409, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_163 :
    b5bl_04bb_odBoxOk 6
      ⟨5409, 5537, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_164 :
    b5bl_04bb_odBoxOk 6
      ⟨5537, 5665, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_165 :
    b5bl_04bb_odBoxOk 6
      ⟨5665, 5793, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_166 :
    b5bl_04bb_odBoxOk 6
      ⟨5793, 5921, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_167 :
    b5bl_04bb_odBoxOk 6
      ⟨5921, 6049, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_168 :
    b5bl_04bb_odBoxOk 6
      ⟨6049, 6177, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_169 :
    b5bl_04bb_odBoxOk 6
      ⟨6177, 6305, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_170 :
    b5bl_04bb_odBoxOk 6
      ⟨6305, 6433, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_171 :
    b5bl_04bb_odBoxOk 6
      ⟨6433, 6561, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_172 :
    b5bl_04bb_odBoxOk 6
      ⟨6561, 6689, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_173 :
    b5bl_04bb_odBoxOk 6
      ⟨6689, 6817, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_174 :
    b5bl_04bb_odBoxOk 6
      ⟨6817, 6945, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_175 :
    b5bl_04bb_odBoxOk 6
      ⟨6945, 7201, 256, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_176 :
    b5bl_04bb_odBoxOk 6
      ⟨7201, 7457, 256, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_177 :
    b5bl_04bb_odBoxOk 6
      ⟨7457, 7713, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_178 :
    b5bl_04bb_odBoxOk 6
      ⟨7713, 7969, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_179 :
    b5bl_04bb_odBoxOk 6
      ⟨7969, 8225, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_180 :
    b5bl_04bb_odBoxOk 6
      ⟨8225, 8481, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_181 :
    b5bl_04bb_odBoxOk 6
      ⟨8481, 8737, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_182 :
    b5bl_04bb_odBoxOk 6
      ⟨8737, 8993, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_183 :
    b5bl_04bb_odBoxOk 6
      ⟨8993, 9249, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_184 :
    b5bl_04bb_odBoxOk 6
      ⟨9249, 9505, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_185 :
    b5bl_04bb_odBoxOk 6
      ⟨9505, 9761, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_186 :
    b5bl_04bb_odBoxOk 6
      ⟨9761, 10017, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_187 :
    b5bl_04bb_odBoxOk 6
      ⟨10017, 10273, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_188 :
    b5bl_04bb_odBoxOk 6
      ⟨10273, 10529, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_189 :
    b5bl_04bb_odBoxOk 6
      ⟨10529, 10785, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_190 :
    b5bl_04bb_odBoxOk 6
      ⟨10785, 11041, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_191 :
    b5bl_04bb_odBoxOk 6
      ⟨11041, 11297, 256, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_192 :
    b5bl_04bb_odBoxOk 6
      ⟨11297, 11809, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_193 :
    b5bl_04bb_odBoxOk 6
      ⟨11809, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 6
      48 1
      2273 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 6
      48 1
      7 1 (b5bl_04bb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_59 <|
  hr
private theorem b5bl_04bb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 6
      48 1
      3153 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 6
      48 1
      2273 256 (b5bl_04bb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_119 <|
  hr
private theorem b5bl_04bb_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 6
      48 1
      8225 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 6
      48 1
      3153 256 (b5bl_04bb_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_179 <|
  hr
private theorem b5bl_04bb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 6
      48 1
      8225 256 b5bl_04bb_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od6_193 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_04bb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 6
      48 1
      7 1 b5bl_04bb_od6_boxes = true :=
  b5bl_04bb_od6_ok_s0 <|
  b5bl_04bb_od6_ok_s1 <|
  b5bl_04bb_od6_ok_s2 <|
  b5bl_04bb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
