/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02bbabbCore

/-!
# Mixed Odd Chunk 6 for `[0.516875,0.517]x[1.396625,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t07p_02bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02bbabb_od6_0 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_1 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨113, 115, 16, 41, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_2 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨115, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_3 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_4 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_5 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_6 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_7 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_8 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨122, 123, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_9 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_10 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_11 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_12 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_13 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_14 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨251, 252, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_15 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_16 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_17 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨506, 507, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_18 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨1014, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_19 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_20 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨1016, 1017, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_21 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2034, 2035, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_22 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2035, 2036, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_23 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2036, 2037, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_24 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2037, 2038, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_25 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2038, 2039, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_26 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2039, 2041, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_27 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2041, 2043, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_28 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2043, 2045, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_29 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2045, 2049, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_30 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2049, 2053, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_31 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2053, 2057, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_32 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2057, 2065, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_33 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2065, 2073, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_34 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2073, 2081, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_35 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2081, 2089, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_36 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2089, 2097, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_37 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2097, 2113, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_38 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2113, 2129, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_39 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2129, 2145, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_40 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2145, 2161, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_41 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2161, 2177, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_42 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2177, 2193, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_43 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2193, 2209, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_44 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2209, 2225, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_45 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2225, 2241, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_46 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2241, 2273, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_47 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2273, 2305, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_48 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2305, 2337, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_49 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2337, 2369, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_50 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2369, 2401, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_51 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2401, 2433, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_52 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2433, 2465, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_53 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2465, 2497, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_54 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2497, 2529, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_55 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2529, 2561, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_56 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2561, 2593, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_57 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2593, 2625, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_58 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2625, 2657, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_59 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2657, 2689, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_60 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2689, 2721, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_61 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2721, 2753, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_62 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2753, 2785, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_63 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2785, 2817, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_64 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2817, 2833, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_65 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2833, 2849, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_66 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2849, 2865, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_67 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2865, 2881, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_68 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2881, 2897, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_69 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2897, 2913, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_70 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2913, 2929, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_71 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2929, 2945, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_72 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2945, 2961, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_73 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2961, 2977, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_74 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2977, 2993, 256, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_75 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨2993, 3001, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_76 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3001, 3009, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_77 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3009, 3017, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_78 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3017, 3025, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_79 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3025, 3033, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_80 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3033, 3041, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_81 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3041, 3049, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_82 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3049, 3057, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_83 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3057, 3065, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_84 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3065, 3073, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_85 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3073, 3081, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_86 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3081, 3089, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_87 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3089, 3097, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_88 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3097, 3105, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_89 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3105, 3113, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_90 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3113, 3129, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_91 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3129, 3145, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_92 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3145, 3161, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_93 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3161, 3177, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_94 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3177, 3193, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_95 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3193, 3209, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_96 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3209, 3225, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_97 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3225, 3241, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_98 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3241, 3273, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_99 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3273, 3305, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_100 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3305, 3337, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_101 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3337, 3369, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_102 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3369, 3401, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_103 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3401, 3433, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_104 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3433, 3465, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_105 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3465, 3497, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_106 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3497, 3529, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_107 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3529, 3593, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_108 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3593, 3657, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_109 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3657, 3721, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_110 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3721, 3785, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_111 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3785, 3849, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_112 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3849, 3913, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_113 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3913, 3977, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_114 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨3977, 4041, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_115 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨4041, 4105, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_116 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨4105, 4169, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_117 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨4169, 4233, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_118 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨4233, 4361, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_119 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨4361, 4489, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_120 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨4489, 4617, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_121 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨4617, 4745, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_122 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨4745, 4873, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_123 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨4873, 5001, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_124 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨5001, 5129, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_125 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨5129, 5257, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_126 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨5257, 5385, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_127 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨5385, 5513, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_128 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨5513, 5641, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_129 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨5641, 5769, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_130 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨5769, 6025, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_131 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨6025, 6281, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_132 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨6281, 6537, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_133 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨6537, 6793, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_134 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨6793, 7049, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_135 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨7049, 7305, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_136 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨7305, 7561, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_137 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨7561, 7817, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_138 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨7817, 8073, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_139 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨8073, 8329, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_140 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨8329, 8585, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_141 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨8585, 8841, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_142 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨8841, 9097, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_143 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨9097, 9353, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_144 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨9353, 9865, 256, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_145 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨9865, 10377, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_146 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨10377, 10889, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_147 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨10889, 11401, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_148 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨22802, 23689, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_149 :
    m9t07p_02bbabb_odBoxOk 6
      ⟨23689, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 6
      48 1
      2689 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 6
      48 1
      7 1 (m9t07p_02bbabb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_59 <|
  hr
private theorem m9t07p_02bbabb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 6
      48 1
      4489 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 6
      48 1
      2689 256 (m9t07p_02bbabb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_119 <|
  hr
private theorem m9t07p_02bbabb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 6
      48 1
      4489 256 m9t07p_02bbabb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od6_149 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_02bbabb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 6
      48 1
      7 1 m9t07p_02bbabb_od6_boxes = true :=
  m9t07p_02bbabb_od6_ok_s0 <|
  m9t07p_02bbabb_od6_ok_s1 <|
  m9t07p_02bbabb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
