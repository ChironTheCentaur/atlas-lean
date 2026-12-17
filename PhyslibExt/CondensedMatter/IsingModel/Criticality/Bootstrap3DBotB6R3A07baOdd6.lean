/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07baCore

/-!
# Mixed Odd Chunk 6 for `[0.517525,0.517613]x[1.39875,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r3a_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_07ba_od6_0 :
    b6r3a_07ba_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_1 :
    b6r3a_07ba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_2 :
    b6r3a_07ba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_3 :
    b6r3a_07ba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_4 :
    b6r3a_07ba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_5 :
    b6r3a_07ba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_6 :
    b6r3a_07ba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_7 :
    b6r3a_07ba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_8 :
    b6r3a_07ba_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_9 :
    b6r3a_07ba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_10 :
    b6r3a_07ba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_11 :
    b6r3a_07ba_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_12 :
    b6r3a_07ba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_13 :
    b6r3a_07ba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_14 :
    b6r3a_07ba_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_15 :
    b6r3a_07ba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_16 :
    b6r3a_07ba_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_17 :
    b6r3a_07ba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_18 :
    b6r3a_07ba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_19 :
    b6r3a_07ba_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_20 :
    b6r3a_07ba_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_21 :
    b6r3a_07ba_odBoxOk 6
      ⟨1012, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_22 :
    b6r3a_07ba_odBoxOk 6
      ⟨1013, 1014, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_23 :
    b6r3a_07ba_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_24 :
    b6r3a_07ba_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_25 :
    b6r3a_07ba_odBoxOk 6
      ⟨2032, 2033, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_26 :
    b6r3a_07ba_odBoxOk 6
      ⟨2033, 2034, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_27 :
    b6r3a_07ba_odBoxOk 6
      ⟨2034, 2035, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_28 :
    b6r3a_07ba_odBoxOk 6
      ⟨2035, 2036, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_29 :
    b6r3a_07ba_odBoxOk 6
      ⟨2036, 2037, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_30 :
    b6r3a_07ba_odBoxOk 6
      ⟨2037, 2039, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_31 :
    b6r3a_07ba_odBoxOk 6
      ⟨2039, 2041, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_32 :
    b6r3a_07ba_odBoxOk 6
      ⟨2041, 2043, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_33 :
    b6r3a_07ba_odBoxOk 6
      ⟨2043, 2047, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_34 :
    b6r3a_07ba_odBoxOk 6
      ⟨2047, 2051, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_35 :
    b6r3a_07ba_odBoxOk 6
      ⟨2051, 2055, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_36 :
    b6r3a_07ba_odBoxOk 6
      ⟨2055, 2059, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_37 :
    b6r3a_07ba_odBoxOk 6
      ⟨2059, 2067, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_38 :
    b6r3a_07ba_odBoxOk 6
      ⟨2067, 2075, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_39 :
    b6r3a_07ba_odBoxOk 6
      ⟨2075, 2083, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_40 :
    b6r3a_07ba_odBoxOk 6
      ⟨2083, 2091, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_41 :
    b6r3a_07ba_odBoxOk 6
      ⟨2091, 2099, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_42 :
    b6r3a_07ba_odBoxOk 6
      ⟨2099, 2107, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_43 :
    b6r3a_07ba_odBoxOk 6
      ⟨2107, 2123, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_44 :
    b6r3a_07ba_odBoxOk 6
      ⟨2123, 2139, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_45 :
    b6r3a_07ba_odBoxOk 6
      ⟨2139, 2155, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_46 :
    b6r3a_07ba_odBoxOk 6
      ⟨2155, 2171, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_47 :
    b6r3a_07ba_odBoxOk 6
      ⟨2171, 2187, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_48 :
    b6r3a_07ba_odBoxOk 6
      ⟨2187, 2203, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_49 :
    b6r3a_07ba_odBoxOk 6
      ⟨2203, 2219, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_50 :
    b6r3a_07ba_odBoxOk 6
      ⟨2219, 2235, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_51 :
    b6r3a_07ba_odBoxOk 6
      ⟨2235, 2251, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_52 :
    b6r3a_07ba_odBoxOk 6
      ⟨2251, 2267, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_53 :
    b6r3a_07ba_odBoxOk 6
      ⟨2267, 2299, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_54 :
    b6r3a_07ba_odBoxOk 6
      ⟨2299, 2331, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_55 :
    b6r3a_07ba_odBoxOk 6
      ⟨2331, 2363, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_56 :
    b6r3a_07ba_odBoxOk 6
      ⟨2363, 2395, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_57 :
    b6r3a_07ba_odBoxOk 6
      ⟨2395, 2427, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_58 :
    b6r3a_07ba_odBoxOk 6
      ⟨2427, 2459, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_59 :
    b6r3a_07ba_odBoxOk 6
      ⟨2459, 2491, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_60 :
    b6r3a_07ba_odBoxOk 6
      ⟨2491, 2523, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_61 :
    b6r3a_07ba_odBoxOk 6
      ⟨2523, 2555, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_62 :
    b6r3a_07ba_odBoxOk 6
      ⟨2555, 2587, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_63 :
    b6r3a_07ba_odBoxOk 6
      ⟨2587, 2619, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_64 :
    b6r3a_07ba_odBoxOk 6
      ⟨2619, 2651, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_65 :
    b6r3a_07ba_odBoxOk 6
      ⟨2651, 2683, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_66 :
    b6r3a_07ba_odBoxOk 6
      ⟨2683, 2715, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_67 :
    b6r3a_07ba_odBoxOk 6
      ⟨2715, 2747, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_68 :
    b6r3a_07ba_odBoxOk 6
      ⟨2747, 2779, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_69 :
    b6r3a_07ba_odBoxOk 6
      ⟨2779, 2795, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_70 :
    b6r3a_07ba_odBoxOk 6
      ⟨2795, 2811, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_71 :
    b6r3a_07ba_odBoxOk 6
      ⟨2811, 2827, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_72 :
    b6r3a_07ba_odBoxOk 6
      ⟨2827, 2843, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_73 :
    b6r3a_07ba_odBoxOk 6
      ⟨2843, 2859, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_74 :
    b6r3a_07ba_odBoxOk 6
      ⟨2859, 2875, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_75 :
    b6r3a_07ba_odBoxOk 6
      ⟨2875, 2891, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_76 :
    b6r3a_07ba_odBoxOk 6
      ⟨2891, 2907, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_77 :
    b6r3a_07ba_odBoxOk 6
      ⟨2907, 2923, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_78 :
    b6r3a_07ba_odBoxOk 6
      ⟨2923, 2939, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_79 :
    b6r3a_07ba_odBoxOk 6
      ⟨2939, 2955, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_80 :
    b6r3a_07ba_odBoxOk 6
      ⟨2955, 2971, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_81 :
    b6r3a_07ba_odBoxOk 6
      ⟨2971, 2979, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_82 :
    b6r3a_07ba_odBoxOk 6
      ⟨2979, 2987, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_83 :
    b6r3a_07ba_odBoxOk 6
      ⟨2987, 2995, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_84 :
    b6r3a_07ba_odBoxOk 6
      ⟨2995, 3003, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_85 :
    b6r3a_07ba_odBoxOk 6
      ⟨3003, 3011, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_86 :
    b6r3a_07ba_odBoxOk 6
      ⟨3011, 3019, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_87 :
    b6r3a_07ba_odBoxOk 6
      ⟨3019, 3027, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_88 :
    b6r3a_07ba_odBoxOk 6
      ⟨3027, 3035, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_89 :
    b6r3a_07ba_odBoxOk 6
      ⟨3035, 3043, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_90 :
    b6r3a_07ba_odBoxOk 6
      ⟨3043, 3047, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_91 :
    b6r3a_07ba_odBoxOk 6
      ⟨3047, 3051, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_92 :
    b6r3a_07ba_odBoxOk 6
      ⟨3051, 3055, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_93 :
    b6r3a_07ba_odBoxOk 6
      ⟨3055, 3059, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_94 :
    b6r3a_07ba_odBoxOk 6
      ⟨3059, 3063, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_95 :
    b6r3a_07ba_odBoxOk 6
      ⟨3063, 3067, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_96 :
    b6r3a_07ba_odBoxOk 6
      ⟨3067, 3071, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_97 :
    b6r3a_07ba_odBoxOk 6
      ⟨3071, 3075, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_98 :
    b6r3a_07ba_odBoxOk 6
      ⟨3075, 3079, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_99 :
    b6r3a_07ba_odBoxOk 6
      ⟨3079, 3083, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_100 :
    b6r3a_07ba_odBoxOk 6
      ⟨3083, 3087, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_101 :
    b6r3a_07ba_odBoxOk 6
      ⟨3087, 3091, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_102 :
    b6r3a_07ba_odBoxOk 6
      ⟨3091, 3095, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_103 :
    b6r3a_07ba_odBoxOk 6
      ⟨3095, 3103, 256, 36, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_104 :
    b6r3a_07ba_odBoxOk 6
      ⟨3103, 3111, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_105 :
    b6r3a_07ba_odBoxOk 6
      ⟨3111, 3119, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_106 :
    b6r3a_07ba_odBoxOk 6
      ⟨3119, 3127, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_107 :
    b6r3a_07ba_odBoxOk 6
      ⟨3127, 3135, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_108 :
    b6r3a_07ba_odBoxOk 6
      ⟨3135, 3143, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_109 :
    b6r3a_07ba_odBoxOk 6
      ⟨3143, 3151, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_110 :
    b6r3a_07ba_odBoxOk 6
      ⟨3151, 3167, 256, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_111 :
    b6r3a_07ba_odBoxOk 6
      ⟨3167, 3183, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_112 :
    b6r3a_07ba_odBoxOk 6
      ⟨3183, 3199, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_113 :
    b6r3a_07ba_odBoxOk 6
      ⟨3199, 3215, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_114 :
    b6r3a_07ba_odBoxOk 6
      ⟨3215, 3231, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_115 :
    b6r3a_07ba_odBoxOk 6
      ⟨3231, 3247, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_116 :
    b6r3a_07ba_odBoxOk 6
      ⟨3247, 3263, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_117 :
    b6r3a_07ba_odBoxOk 6
      ⟨3263, 3279, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_118 :
    b6r3a_07ba_odBoxOk 6
      ⟨3279, 3295, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_119 :
    b6r3a_07ba_odBoxOk 6
      ⟨3295, 3327, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_120 :
    b6r3a_07ba_odBoxOk 6
      ⟨3327, 3359, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_121 :
    b6r3a_07ba_odBoxOk 6
      ⟨3359, 3391, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_122 :
    b6r3a_07ba_odBoxOk 6
      ⟨3391, 3423, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_123 :
    b6r3a_07ba_odBoxOk 6
      ⟨3423, 3455, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_124 :
    b6r3a_07ba_odBoxOk 6
      ⟨3455, 3487, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_125 :
    b6r3a_07ba_odBoxOk 6
      ⟨3487, 3519, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_126 :
    b6r3a_07ba_odBoxOk 6
      ⟨3519, 3551, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_127 :
    b6r3a_07ba_odBoxOk 6
      ⟨3551, 3583, 256, 35, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_128 :
    b6r3a_07ba_odBoxOk 6
      ⟨3583, 3615, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_129 :
    b6r3a_07ba_odBoxOk 6
      ⟨3615, 3647, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_130 :
    b6r3a_07ba_odBoxOk 6
      ⟨3647, 3711, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_131 :
    b6r3a_07ba_odBoxOk 6
      ⟨3711, 3775, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_132 :
    b6r3a_07ba_odBoxOk 6
      ⟨3775, 3839, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_133 :
    b6r3a_07ba_odBoxOk 6
      ⟨3839, 3903, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_134 :
    b6r3a_07ba_odBoxOk 6
      ⟨3903, 3967, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_135 :
    b6r3a_07ba_odBoxOk 6
      ⟨3967, 4031, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_136 :
    b6r3a_07ba_odBoxOk 6
      ⟨4031, 4095, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_137 :
    b6r3a_07ba_odBoxOk 6
      ⟨4095, 4159, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_138 :
    b6r3a_07ba_odBoxOk 6
      ⟨4159, 4223, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_139 :
    b6r3a_07ba_odBoxOk 6
      ⟨4223, 4287, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_140 :
    b6r3a_07ba_odBoxOk 6
      ⟨4287, 4351, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_141 :
    b6r3a_07ba_odBoxOk 6
      ⟨4351, 4415, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_142 :
    b6r3a_07ba_odBoxOk 6
      ⟨4415, 4479, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_143 :
    b6r3a_07ba_odBoxOk 6
      ⟨4479, 4607, 256, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_144 :
    b6r3a_07ba_odBoxOk 6
      ⟨4607, 4735, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_145 :
    b6r3a_07ba_odBoxOk 6
      ⟨4735, 4863, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_146 :
    b6r3a_07ba_odBoxOk 6
      ⟨4863, 4991, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_147 :
    b6r3a_07ba_odBoxOk 6
      ⟨4991, 5119, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_148 :
    b6r3a_07ba_odBoxOk 6
      ⟨5119, 5247, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_149 :
    b6r3a_07ba_odBoxOk 6
      ⟨5247, 5375, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_150 :
    b6r3a_07ba_odBoxOk 6
      ⟨5375, 5503, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_151 :
    b6r3a_07ba_odBoxOk 6
      ⟨5503, 5631, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_152 :
    b6r3a_07ba_odBoxOk 6
      ⟨5631, 5759, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_153 :
    b6r3a_07ba_odBoxOk 6
      ⟨5759, 5887, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_154 :
    b6r3a_07ba_odBoxOk 6
      ⟨5887, 6015, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_155 :
    b6r3a_07ba_odBoxOk 6
      ⟨6015, 6143, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_156 :
    b6r3a_07ba_odBoxOk 6
      ⟨6143, 6271, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_157 :
    b6r3a_07ba_odBoxOk 6
      ⟨6271, 6399, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_158 :
    b6r3a_07ba_odBoxOk 6
      ⟨6399, 6655, 256, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_159 :
    b6r3a_07ba_odBoxOk 6
      ⟨6655, 6911, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_160 :
    b6r3a_07ba_odBoxOk 6
      ⟨6911, 7167, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_161 :
    b6r3a_07ba_odBoxOk 6
      ⟨7167, 7423, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_162 :
    b6r3a_07ba_odBoxOk 6
      ⟨7423, 7679, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_163 :
    b6r3a_07ba_odBoxOk 6
      ⟨7679, 7935, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_164 :
    b6r3a_07ba_odBoxOk 6
      ⟨7935, 8191, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_165 :
    b6r3a_07ba_odBoxOk 6
      ⟨8191, 8447, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_166 :
    b6r3a_07ba_odBoxOk 6
      ⟨8447, 8703, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_167 :
    b6r3a_07ba_odBoxOk 6
      ⟨8703, 8959, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_168 :
    b6r3a_07ba_odBoxOk 6
      ⟨8959, 9215, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_169 :
    b6r3a_07ba_odBoxOk 6
      ⟨9215, 9471, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_170 :
    b6r3a_07ba_odBoxOk 6
      ⟨9471, 9727, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_171 :
    b6r3a_07ba_odBoxOk 6
      ⟨9727, 9983, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_172 :
    b6r3a_07ba_odBoxOk 6
      ⟨9983, 10239, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_173 :
    b6r3a_07ba_odBoxOk 6
      ⟨10239, 10495, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_174 :
    b6r3a_07ba_odBoxOk 6
      ⟨10495, 10751, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_175 :
    b6r3a_07ba_odBoxOk 6
      ⟨10751, 11263, 256, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_176 :
    b6r3a_07ba_odBoxOk 6
      ⟨11263, 11775, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_177 :
    b6r3a_07ba_odBoxOk 6
      ⟨11775, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07ba_pPos b6r3a_07ba_pNeg b6r3a_07ba_pPosCol b6r3a_07ba_pNegCol
      41402 41409 111900 111920 80000 6
      48 1
      2491 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07ba_pPos b6r3a_07ba_pNeg b6r3a_07ba_pPosCol b6r3a_07ba_pNegCol
      41402 41409 111900 111920 80000 6
      48 1
      7 1 (b6r3a_07ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_59 <|
  hr
private theorem b6r3a_07ba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07ba_pPos b6r3a_07ba_pNeg b6r3a_07ba_pPosCol b6r3a_07ba_pNegCol
      41402 41409 111900 111920 80000 6
      48 1
      3327 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07ba_pPos b6r3a_07ba_pNeg b6r3a_07ba_pPosCol b6r3a_07ba_pNegCol
      41402 41409 111900 111920 80000 6
      48 1
      2491 256 (b6r3a_07ba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_119 <|
  hr
private theorem b6r3a_07ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07ba_pPos b6r3a_07ba_pNeg b6r3a_07ba_pPosCol b6r3a_07ba_pNegCol
      41402 41409 111900 111920 80000 6
      48 1
      3327 256 b6r3a_07ba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od6_177 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_07ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07ba_pPos b6r3a_07ba_pNeg b6r3a_07ba_pPosCol b6r3a_07ba_pNegCol
      41402 41409 111900 111920 80000 6
      48 1
      7 1 b6r3a_07ba_od6_boxes = true :=
  b6r3a_07ba_od6_ok_s0 <|
  b6r3a_07ba_od6_ok_s1 <|
  b6r3a_07ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
