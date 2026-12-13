/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbbbbCore

/-!
# Mixed Odd Chunk 6 for `[0.518312,0.5184]x[1.397375,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r1_03bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03bbbbb_od6_0 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨112, 113, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_1 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_2 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_3 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_4 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_5 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_6 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_7 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_8 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_9 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_10 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_11 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_12 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_13 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_14 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_15 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_16 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨250, 251, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_17 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_18 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_19 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨504, 505, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_20 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨1010, 1011, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_21 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨1011, 1012, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_22 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨1012, 1013, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_23 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2026, 2027, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_24 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2027, 2028, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_25 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2028, 2029, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_26 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4058, 4059, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_27 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4059, 4060, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_28 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4060, 4061, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_29 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4061, 4062, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_30 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2031, 2032, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_31 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2032, 2033, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_32 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2033, 2035, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_33 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2035, 2037, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_34 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2037, 2039, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_35 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2039, 2043, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_36 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2043, 2047, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_37 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2047, 2051, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_38 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2051, 2059, 256, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_39 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2059, 2067, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_40 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2067, 2075, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_41 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2075, 2083, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_42 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2083, 2091, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_43 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2091, 2099, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_44 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2099, 2115, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_45 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2115, 2131, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_46 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2131, 2147, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_47 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2147, 2163, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_48 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2163, 2179, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_49 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2179, 2195, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_50 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2195, 2211, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_51 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2211, 2227, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_52 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2227, 2243, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_53 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2243, 2275, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_54 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2275, 2307, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_55 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2307, 2339, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_56 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2339, 2371, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_57 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2371, 2403, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_58 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2403, 2435, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_59 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2435, 2467, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_60 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2467, 2499, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_61 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2499, 2531, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_62 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2531, 2563, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_63 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2563, 2595, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_64 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2595, 2627, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_65 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2627, 2659, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_66 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2659, 2691, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_67 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2691, 2723, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_68 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2723, 2755, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_69 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2755, 2787, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_70 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2787, 2819, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_71 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2819, 2851, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_72 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2851, 2867, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_73 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2867, 2883, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_74 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2883, 2899, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_75 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2899, 2915, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_76 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2915, 2931, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_77 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2931, 2947, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_78 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2947, 2963, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_79 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2963, 2979, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_80 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2979, 2995, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_81 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨2995, 3011, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_82 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3011, 3027, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_83 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3027, 3043, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_84 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3043, 3051, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_85 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3051, 3059, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_86 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3059, 3067, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_87 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3067, 3075, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_88 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3075, 3083, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_89 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3083, 3091, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_90 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3091, 3099, 256, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_91 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3099, 3103, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_92 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3103, 3107, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_93 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3107, 3111, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_94 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3111, 3115, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_95 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3115, 3119, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_96 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3119, 3123, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_97 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3123, 3127, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_98 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3127, 3131, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_99 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3131, 3135, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_100 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3135, 3139, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_101 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3139, 3143, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_102 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3143, 3147, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_103 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3147, 3155, 256, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_104 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3155, 3163, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_105 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3163, 3171, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_106 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3171, 3179, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_107 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3179, 3187, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_108 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3187, 3195, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_109 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3195, 3203, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_110 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3203, 3219, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_111 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3219, 3235, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_112 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3235, 3251, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_113 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3251, 3267, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_114 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3267, 3283, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_115 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3283, 3299, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_116 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3299, 3315, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_117 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3315, 3331, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_118 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3331, 3363, 256, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_119 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3363, 3395, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_120 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3395, 3427, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_121 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3427, 3459, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_122 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3459, 3491, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_123 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3491, 3523, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_124 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3523, 3555, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_125 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3555, 3587, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_126 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3587, 3619, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_127 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3619, 3651, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_128 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3651, 3715, 256, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_129 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3715, 3779, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_130 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3779, 3843, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_131 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3843, 3907, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_132 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3907, 3971, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_133 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨3971, 4035, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_134 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4035, 4099, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_135 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4099, 4163, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_136 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4163, 4227, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_137 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4227, 4291, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_138 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4291, 4355, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_139 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4355, 4419, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_140 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4419, 4547, 256, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_141 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4547, 4675, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_142 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4675, 4803, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_143 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4803, 4931, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_144 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨4931, 5059, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_145 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨5059, 5187, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_146 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨5187, 5315, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_147 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨5315, 5443, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_148 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨5443, 5571, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_149 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨5571, 5699, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_150 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨5699, 5827, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_151 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨5827, 5955, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_152 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨5955, 6083, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_153 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨6083, 6211, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_154 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨6211, 6467, 256, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_155 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨6467, 6723, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_156 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨6723, 6979, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_157 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨6979, 7235, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_158 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨7235, 7491, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_159 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨7491, 7747, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_160 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨7747, 8003, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_161 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨8003, 8259, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_162 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨8259, 8515, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_163 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨8515, 8771, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_164 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨8771, 9027, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_165 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨9027, 9283, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_166 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨9283, 9539, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_167 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨9539, 9795, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_168 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨9795, 10051, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_169 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨10051, 10563, 256, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_170 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨10563, 11075, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_171 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨11075, 11587, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_172 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨23174, 23875, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_173 :
    b6r1_03bbbbb_odBoxOk 6
      ⟨23875, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 6
      48 1
      2467 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 6
      48 1
      7 1 (b6r1_03bbbbb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_59 <|
  hr
private theorem b6r1_03bbbbb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 6
      48 1
      3395 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 6
      48 1
      2467 256 (b6r1_03bbbbb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_119 <|
  hr
private theorem b6r1_03bbbbb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 6
      48 1
      3395 256 b6r1_03bbbbb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od6_173 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_03bbbbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 6
      48 1
      7 1 b6r1_03bbbbb_od6_boxes = true :=
  b6r1_03bbbbb_od6_ok_s0 <|
  b6r1_03bbbbb_od6_ok_s1 <|
  b6r1_03bbbbb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
