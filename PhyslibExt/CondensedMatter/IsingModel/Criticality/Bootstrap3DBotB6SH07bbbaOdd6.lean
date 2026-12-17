/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.517613,0.517656]x[1.397875,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6sh_07bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bbba_od6_0 :
    b6sh_07bbba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_1 :
    b6sh_07bbba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_2 :
    b6sh_07bbba_odBoxOk 6
      ⟨57, 58, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_3 :
    b6sh_07bbba_odBoxOk 6
      ⟨58, 59, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_4 :
    b6sh_07bbba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_5 :
    b6sh_07bbba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_6 :
    b6sh_07bbba_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_7 :
    b6sh_07bbba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_8 :
    b6sh_07bbba_odBoxOk 6
      ⟨122, 123, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_9 :
    b6sh_07bbba_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_10 :
    b6sh_07bbba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_11 :
    b6sh_07bbba_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_12 :
    b6sh_07bbba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_13 :
    b6sh_07bbba_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_14 :
    b6sh_07bbba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_15 :
    b6sh_07bbba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_16 :
    b6sh_07bbba_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_17 :
    b6sh_07bbba_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_18 :
    b6sh_07bbba_odBoxOk 6
      ⟨506, 507, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_19 :
    b6sh_07bbba_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_20 :
    b6sh_07bbba_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_21 :
    b6sh_07bbba_odBoxOk 6
      ⟨2032, 2033, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_22 :
    b6sh_07bbba_odBoxOk 6
      ⟨2033, 2034, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_23 :
    b6sh_07bbba_odBoxOk 6
      ⟨2034, 2035, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_24 :
    b6sh_07bbba_odBoxOk 6
      ⟨2035, 2036, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_25 :
    b6sh_07bbba_odBoxOk 6
      ⟨2036, 2037, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_26 :
    b6sh_07bbba_odBoxOk 6
      ⟨2037, 2039, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_27 :
    b6sh_07bbba_odBoxOk 6
      ⟨2039, 2041, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_28 :
    b6sh_07bbba_odBoxOk 6
      ⟨2041, 2043, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_29 :
    b6sh_07bbba_odBoxOk 6
      ⟨2043, 2047, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_30 :
    b6sh_07bbba_odBoxOk 6
      ⟨2047, 2051, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_31 :
    b6sh_07bbba_odBoxOk 6
      ⟨2051, 2055, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_32 :
    b6sh_07bbba_odBoxOk 6
      ⟨2055, 2059, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_33 :
    b6sh_07bbba_odBoxOk 6
      ⟨2059, 2067, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_34 :
    b6sh_07bbba_odBoxOk 6
      ⟨2067, 2075, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_35 :
    b6sh_07bbba_odBoxOk 6
      ⟨2075, 2083, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_36 :
    b6sh_07bbba_odBoxOk 6
      ⟨2083, 2091, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_37 :
    b6sh_07bbba_odBoxOk 6
      ⟨2091, 2099, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_38 :
    b6sh_07bbba_odBoxOk 6
      ⟨2099, 2115, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_39 :
    b6sh_07bbba_odBoxOk 6
      ⟨2115, 2131, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_40 :
    b6sh_07bbba_odBoxOk 6
      ⟨2131, 2147, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_41 :
    b6sh_07bbba_odBoxOk 6
      ⟨2147, 2163, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_42 :
    b6sh_07bbba_odBoxOk 6
      ⟨2163, 2179, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_43 :
    b6sh_07bbba_odBoxOk 6
      ⟨2179, 2195, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_44 :
    b6sh_07bbba_odBoxOk 6
      ⟨2195, 2211, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_45 :
    b6sh_07bbba_odBoxOk 6
      ⟨2211, 2227, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_46 :
    b6sh_07bbba_odBoxOk 6
      ⟨2227, 2243, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_47 :
    b6sh_07bbba_odBoxOk 6
      ⟨2243, 2259, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_48 :
    b6sh_07bbba_odBoxOk 6
      ⟨2259, 2291, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_49 :
    b6sh_07bbba_odBoxOk 6
      ⟨2291, 2323, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_50 :
    b6sh_07bbba_odBoxOk 6
      ⟨2323, 2355, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_51 :
    b6sh_07bbba_odBoxOk 6
      ⟨2355, 2387, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_52 :
    b6sh_07bbba_odBoxOk 6
      ⟨2387, 2419, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_53 :
    b6sh_07bbba_odBoxOk 6
      ⟨2419, 2451, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_54 :
    b6sh_07bbba_odBoxOk 6
      ⟨2451, 2483, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_55 :
    b6sh_07bbba_odBoxOk 6
      ⟨2483, 2515, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_56 :
    b6sh_07bbba_odBoxOk 6
      ⟨2515, 2547, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_57 :
    b6sh_07bbba_odBoxOk 6
      ⟨2547, 2579, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_58 :
    b6sh_07bbba_odBoxOk 6
      ⟨2579, 2611, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_59 :
    b6sh_07bbba_odBoxOk 6
      ⟨2611, 2643, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_60 :
    b6sh_07bbba_odBoxOk 6
      ⟨2643, 2675, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_61 :
    b6sh_07bbba_odBoxOk 6
      ⟨2675, 2707, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_62 :
    b6sh_07bbba_odBoxOk 6
      ⟨2707, 2739, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_63 :
    b6sh_07bbba_odBoxOk 6
      ⟨2739, 2771, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_64 :
    b6sh_07bbba_odBoxOk 6
      ⟨2771, 2787, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_65 :
    b6sh_07bbba_odBoxOk 6
      ⟨2787, 2803, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_66 :
    b6sh_07bbba_odBoxOk 6
      ⟨2803, 2819, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_67 :
    b6sh_07bbba_odBoxOk 6
      ⟨2819, 2835, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_68 :
    b6sh_07bbba_odBoxOk 6
      ⟨2835, 2851, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_69 :
    b6sh_07bbba_odBoxOk 6
      ⟨2851, 2867, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_70 :
    b6sh_07bbba_odBoxOk 6
      ⟨2867, 2883, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_71 :
    b6sh_07bbba_odBoxOk 6
      ⟨2883, 2899, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_72 :
    b6sh_07bbba_odBoxOk 6
      ⟨2899, 2915, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_73 :
    b6sh_07bbba_odBoxOk 6
      ⟨2915, 2931, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_74 :
    b6sh_07bbba_odBoxOk 6
      ⟨2931, 2947, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_75 :
    b6sh_07bbba_odBoxOk 6
      ⟨2947, 2963, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_76 :
    b6sh_07bbba_odBoxOk 6
      ⟨2963, 2979, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_77 :
    b6sh_07bbba_odBoxOk 6
      ⟨2979, 2987, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_78 :
    b6sh_07bbba_odBoxOk 6
      ⟨2987, 2995, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_79 :
    b6sh_07bbba_odBoxOk 6
      ⟨2995, 3003, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_80 :
    b6sh_07bbba_odBoxOk 6
      ⟨3003, 3011, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_81 :
    b6sh_07bbba_odBoxOk 6
      ⟨3011, 3019, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_82 :
    b6sh_07bbba_odBoxOk 6
      ⟨3019, 3027, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_83 :
    b6sh_07bbba_odBoxOk 6
      ⟨3027, 3035, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_84 :
    b6sh_07bbba_odBoxOk 6
      ⟨3035, 3043, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_85 :
    b6sh_07bbba_odBoxOk 6
      ⟨3043, 3047, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_86 :
    b6sh_07bbba_odBoxOk 6
      ⟨3047, 3051, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_87 :
    b6sh_07bbba_odBoxOk 6
      ⟨3051, 3055, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_88 :
    b6sh_07bbba_odBoxOk 6
      ⟨3055, 3059, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_89 :
    b6sh_07bbba_odBoxOk 6
      ⟨3059, 3063, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_90 :
    b6sh_07bbba_odBoxOk 6
      ⟨3063, 3067, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_91 :
    b6sh_07bbba_odBoxOk 6
      ⟨3067, 3071, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_92 :
    b6sh_07bbba_odBoxOk 6
      ⟨3071, 3075, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_93 :
    b6sh_07bbba_odBoxOk 6
      ⟨3075, 3079, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_94 :
    b6sh_07bbba_odBoxOk 6
      ⟨3079, 3083, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_95 :
    b6sh_07bbba_odBoxOk 6
      ⟨3083, 3087, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_96 :
    b6sh_07bbba_odBoxOk 6
      ⟨3087, 3091, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_97 :
    b6sh_07bbba_odBoxOk 6
      ⟨3091, 3095, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_98 :
    b6sh_07bbba_odBoxOk 6
      ⟨3095, 3103, 256, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_99 :
    b6sh_07bbba_odBoxOk 6
      ⟨3103, 3111, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_100 :
    b6sh_07bbba_odBoxOk 6
      ⟨3111, 3119, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_101 :
    b6sh_07bbba_odBoxOk 6
      ⟨3119, 3127, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_102 :
    b6sh_07bbba_odBoxOk 6
      ⟨3127, 3135, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_103 :
    b6sh_07bbba_odBoxOk 6
      ⟨3135, 3143, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_104 :
    b6sh_07bbba_odBoxOk 6
      ⟨3143, 3151, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_105 :
    b6sh_07bbba_odBoxOk 6
      ⟨3151, 3167, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_106 :
    b6sh_07bbba_odBoxOk 6
      ⟨3167, 3183, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_107 :
    b6sh_07bbba_odBoxOk 6
      ⟨3183, 3199, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_108 :
    b6sh_07bbba_odBoxOk 6
      ⟨3199, 3215, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_109 :
    b6sh_07bbba_odBoxOk 6
      ⟨3215, 3231, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_110 :
    b6sh_07bbba_odBoxOk 6
      ⟨3231, 3247, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_111 :
    b6sh_07bbba_odBoxOk 6
      ⟨3247, 3263, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_112 :
    b6sh_07bbba_odBoxOk 6
      ⟨3263, 3279, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_113 :
    b6sh_07bbba_odBoxOk 6
      ⟨3279, 3311, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_114 :
    b6sh_07bbba_odBoxOk 6
      ⟨3311, 3343, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_115 :
    b6sh_07bbba_odBoxOk 6
      ⟨3343, 3375, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_116 :
    b6sh_07bbba_odBoxOk 6
      ⟨3375, 3407, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_117 :
    b6sh_07bbba_odBoxOk 6
      ⟨3407, 3439, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_118 :
    b6sh_07bbba_odBoxOk 6
      ⟨3439, 3471, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_119 :
    b6sh_07bbba_odBoxOk 6
      ⟨3471, 3503, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_120 :
    b6sh_07bbba_odBoxOk 6
      ⟨3503, 3535, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_121 :
    b6sh_07bbba_odBoxOk 6
      ⟨3535, 3567, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_122 :
    b6sh_07bbba_odBoxOk 6
      ⟨3567, 3599, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_123 :
    b6sh_07bbba_odBoxOk 6
      ⟨3599, 3663, 256, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_124 :
    b6sh_07bbba_odBoxOk 6
      ⟨3663, 3727, 256, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_125 :
    b6sh_07bbba_odBoxOk 6
      ⟨3727, 3791, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_126 :
    b6sh_07bbba_odBoxOk 6
      ⟨3791, 3855, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_127 :
    b6sh_07bbba_odBoxOk 6
      ⟨3855, 3919, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_128 :
    b6sh_07bbba_odBoxOk 6
      ⟨3919, 3983, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_129 :
    b6sh_07bbba_odBoxOk 6
      ⟨3983, 4047, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_130 :
    b6sh_07bbba_odBoxOk 6
      ⟨4047, 4111, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_131 :
    b6sh_07bbba_odBoxOk 6
      ⟨4111, 4175, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_132 :
    b6sh_07bbba_odBoxOk 6
      ⟨4175, 4239, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_133 :
    b6sh_07bbba_odBoxOk 6
      ⟨4239, 4303, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_134 :
    b6sh_07bbba_odBoxOk 6
      ⟨4303, 4367, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_135 :
    b6sh_07bbba_odBoxOk 6
      ⟨4367, 4495, 256, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_136 :
    b6sh_07bbba_odBoxOk 6
      ⟨4495, 4623, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_137 :
    b6sh_07bbba_odBoxOk 6
      ⟨4623, 4751, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_138 :
    b6sh_07bbba_odBoxOk 6
      ⟨4751, 4879, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_139 :
    b6sh_07bbba_odBoxOk 6
      ⟨4879, 5007, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_140 :
    b6sh_07bbba_odBoxOk 6
      ⟨5007, 5135, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_141 :
    b6sh_07bbba_odBoxOk 6
      ⟨5135, 5263, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_142 :
    b6sh_07bbba_odBoxOk 6
      ⟨5263, 5391, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_143 :
    b6sh_07bbba_odBoxOk 6
      ⟨5391, 5519, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_144 :
    b6sh_07bbba_odBoxOk 6
      ⟨5519, 5647, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_145 :
    b6sh_07bbba_odBoxOk 6
      ⟨5647, 5775, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_146 :
    b6sh_07bbba_odBoxOk 6
      ⟨5775, 5903, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_147 :
    b6sh_07bbba_odBoxOk 6
      ⟨5903, 6031, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_148 :
    b6sh_07bbba_odBoxOk 6
      ⟨6031, 6159, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_149 :
    b6sh_07bbba_odBoxOk 6
      ⟨6159, 6415, 256, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_150 :
    b6sh_07bbba_odBoxOk 6
      ⟨6415, 6671, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_151 :
    b6sh_07bbba_odBoxOk 6
      ⟨6671, 6927, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_152 :
    b6sh_07bbba_odBoxOk 6
      ⟨6927, 7183, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_153 :
    b6sh_07bbba_odBoxOk 6
      ⟨7183, 7439, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_154 :
    b6sh_07bbba_odBoxOk 6
      ⟨7439, 7695, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_155 :
    b6sh_07bbba_odBoxOk 6
      ⟨7695, 7951, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_156 :
    b6sh_07bbba_odBoxOk 6
      ⟨7951, 8207, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_157 :
    b6sh_07bbba_odBoxOk 6
      ⟨8207, 8463, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_158 :
    b6sh_07bbba_odBoxOk 6
      ⟨8463, 8719, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_159 :
    b6sh_07bbba_odBoxOk 6
      ⟨8719, 8975, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_160 :
    b6sh_07bbba_odBoxOk 6
      ⟨8975, 9231, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_161 :
    b6sh_07bbba_odBoxOk 6
      ⟨9231, 9487, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_162 :
    b6sh_07bbba_odBoxOk 6
      ⟨9487, 9743, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_163 :
    b6sh_07bbba_odBoxOk 6
      ⟨9743, 9999, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_164 :
    b6sh_07bbba_odBoxOk 6
      ⟨9999, 10511, 256, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_165 :
    b6sh_07bbba_odBoxOk 6
      ⟨10511, 11023, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_166 :
    b6sh_07bbba_odBoxOk 6
      ⟨11023, 11535, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_167 :
    b6sh_07bbba_odBoxOk 6
      ⟨23070, 23823, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_168 :
    b6sh_07bbba_odBoxOk 6
      ⟨23823, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 6
      48 1
      2643 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 6
      48 1
      7 1 (b6sh_07bbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_59 <|
  hr
private theorem b6sh_07bbba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 6
      48 1
      3503 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 6
      48 1
      2643 256 (b6sh_07bbba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_119 <|
  hr
private theorem b6sh_07bbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 6
      48 1
      3503 256 b6sh_07bbba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbba_od6_168 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_07bbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbba_pPos b6sh_07bbba_pNeg b6sh_07bbba_pPosCol b6sh_07bbba_pNegCol
      82818 82825 223660 223680 160000 6
      48 1
      7 1 b6sh_07bbba_od6_boxes = true :=
  b6sh_07bbba_od6_ok_s0 <|
  b6sh_07bbba_od6_ok_s1 <|
  b6sh_07bbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
