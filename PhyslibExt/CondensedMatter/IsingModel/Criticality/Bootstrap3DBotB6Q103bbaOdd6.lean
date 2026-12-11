/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbaCore

/-!
# Mixed Odd Chunk 6 for `[0.518225,0.5184]x[1.396,1.39625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6q1_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bba_od6_0 :
    b6q1_03bba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_1 :
    b6q1_03bba_odBoxOk 6
      ⟨113, 115, 16, 41, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_2 :
    b6q1_03bba_odBoxOk 6
      ⟨115, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_3 :
    b6q1_03bba_odBoxOk 6
      ⟨117, 118, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_4 :
    b6q1_03bba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_5 :
    b6q1_03bba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_6 :
    b6q1_03bba_odBoxOk 6
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_7 :
    b6q1_03bba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_8 :
    b6q1_03bba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_9 :
    b6q1_03bba_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_10 :
    b6q1_03bba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_11 :
    b6q1_03bba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_12 :
    b6q1_03bba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_13 :
    b6q1_03bba_odBoxOk 6
      ⟨249, 250, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_14 :
    b6q1_03bba_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_15 :
    b6q1_03bba_odBoxOk 6
      ⟨501, 502, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_16 :
    b6q1_03bba_odBoxOk 6
      ⟨502, 503, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_17 :
    b6q1_03bba_odBoxOk 6
      ⟨1006, 1007, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_18 :
    b6q1_03bba_odBoxOk 6
      ⟨1007, 1008, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_19 :
    b6q1_03bba_odBoxOk 6
      ⟨1008, 1009, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_20 :
    b6q1_03bba_odBoxOk 6
      ⟨1009, 1010, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_21 :
    b6q1_03bba_odBoxOk 6
      ⟨2020, 2021, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_22 :
    b6q1_03bba_odBoxOk 6
      ⟨2021, 2022, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_23 :
    b6q1_03bba_odBoxOk 6
      ⟨2022, 2023, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_24 :
    b6q1_03bba_odBoxOk 6
      ⟨2023, 2025, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_25 :
    b6q1_03bba_odBoxOk 6
      ⟨2025, 2027, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_26 :
    b6q1_03bba_odBoxOk 6
      ⟨2027, 2029, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_27 :
    b6q1_03bba_odBoxOk 6
      ⟨2029, 2033, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_28 :
    b6q1_03bba_odBoxOk 6
      ⟨2033, 2037, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_29 :
    b6q1_03bba_odBoxOk 6
      ⟨2037, 2041, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_30 :
    b6q1_03bba_odBoxOk 6
      ⟨2041, 2049, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_31 :
    b6q1_03bba_odBoxOk 6
      ⟨2049, 2057, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_32 :
    b6q1_03bba_odBoxOk 6
      ⟨2057, 2065, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_33 :
    b6q1_03bba_odBoxOk 6
      ⟨2065, 2073, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_34 :
    b6q1_03bba_odBoxOk 6
      ⟨2073, 2081, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_35 :
    b6q1_03bba_odBoxOk 6
      ⟨2081, 2097, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_36 :
    b6q1_03bba_odBoxOk 6
      ⟨2097, 2113, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_37 :
    b6q1_03bba_odBoxOk 6
      ⟨2113, 2129, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_38 :
    b6q1_03bba_odBoxOk 6
      ⟨2129, 2145, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_39 :
    b6q1_03bba_odBoxOk 6
      ⟨2145, 2161, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_40 :
    b6q1_03bba_odBoxOk 6
      ⟨2161, 2177, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_41 :
    b6q1_03bba_odBoxOk 6
      ⟨2177, 2193, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_42 :
    b6q1_03bba_odBoxOk 6
      ⟨2193, 2225, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_43 :
    b6q1_03bba_odBoxOk 6
      ⟨2225, 2257, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_44 :
    b6q1_03bba_odBoxOk 6
      ⟨2257, 2289, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_45 :
    b6q1_03bba_odBoxOk 6
      ⟨2289, 2321, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_46 :
    b6q1_03bba_odBoxOk 6
      ⟨2321, 2353, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_47 :
    b6q1_03bba_odBoxOk 6
      ⟨2353, 2385, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_48 :
    b6q1_03bba_odBoxOk 6
      ⟨2385, 2417, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_49 :
    b6q1_03bba_odBoxOk 6
      ⟨2417, 2449, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_50 :
    b6q1_03bba_odBoxOk 6
      ⟨2449, 2481, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_51 :
    b6q1_03bba_odBoxOk 6
      ⟨2481, 2513, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_52 :
    b6q1_03bba_odBoxOk 6
      ⟨2513, 2545, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_53 :
    b6q1_03bba_odBoxOk 6
      ⟨2545, 2577, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_54 :
    b6q1_03bba_odBoxOk 6
      ⟨2577, 2609, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_55 :
    b6q1_03bba_odBoxOk 6
      ⟨2609, 2641, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_56 :
    b6q1_03bba_odBoxOk 6
      ⟨2641, 2673, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_57 :
    b6q1_03bba_odBoxOk 6
      ⟨2673, 2705, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_58 :
    b6q1_03bba_odBoxOk 6
      ⟨2705, 2737, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_59 :
    b6q1_03bba_odBoxOk 6
      ⟨2737, 2769, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_60 :
    b6q1_03bba_odBoxOk 6
      ⟨2769, 2801, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_61 :
    b6q1_03bba_odBoxOk 6
      ⟨2801, 2833, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_62 :
    b6q1_03bba_odBoxOk 6
      ⟨2833, 2865, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_63 :
    b6q1_03bba_odBoxOk 6
      ⟨2865, 2897, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_64 :
    b6q1_03bba_odBoxOk 6
      ⟨2897, 2913, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_65 :
    b6q1_03bba_odBoxOk 6
      ⟨2913, 2929, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_66 :
    b6q1_03bba_odBoxOk 6
      ⟨2929, 2945, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_67 :
    b6q1_03bba_odBoxOk 6
      ⟨2945, 2961, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_68 :
    b6q1_03bba_odBoxOk 6
      ⟨2961, 2977, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_69 :
    b6q1_03bba_odBoxOk 6
      ⟨2977, 2993, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_70 :
    b6q1_03bba_odBoxOk 6
      ⟨2993, 3009, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_71 :
    b6q1_03bba_odBoxOk 6
      ⟨3009, 3025, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_72 :
    b6q1_03bba_odBoxOk 6
      ⟨3025, 3041, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_73 :
    b6q1_03bba_odBoxOk 6
      ⟨3041, 3057, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_74 :
    b6q1_03bba_odBoxOk 6
      ⟨3057, 3073, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_75 :
    b6q1_03bba_odBoxOk 6
      ⟨3073, 3081, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_76 :
    b6q1_03bba_odBoxOk 6
      ⟨3081, 3089, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_77 :
    b6q1_03bba_odBoxOk 6
      ⟨3089, 3097, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_78 :
    b6q1_03bba_odBoxOk 6
      ⟨3097, 3105, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_79 :
    b6q1_03bba_odBoxOk 6
      ⟨3105, 3113, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_80 :
    b6q1_03bba_odBoxOk 6
      ⟨3113, 3121, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_81 :
    b6q1_03bba_odBoxOk 6
      ⟨3121, 3129, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_82 :
    b6q1_03bba_odBoxOk 6
      ⟨3129, 3137, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_83 :
    b6q1_03bba_odBoxOk 6
      ⟨3137, 3145, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_84 :
    b6q1_03bba_odBoxOk 6
      ⟨3145, 3153, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_85 :
    b6q1_03bba_odBoxOk 6
      ⟨3153, 3161, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_86 :
    b6q1_03bba_odBoxOk 6
      ⟨3161, 3169, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_87 :
    b6q1_03bba_odBoxOk 6
      ⟨3169, 3177, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_88 :
    b6q1_03bba_odBoxOk 6
      ⟨3177, 3185, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_89 :
    b6q1_03bba_odBoxOk 6
      ⟨3185, 3193, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_90 :
    b6q1_03bba_odBoxOk 6
      ⟨3193, 3209, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_91 :
    b6q1_03bba_odBoxOk 6
      ⟨3209, 3225, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_92 :
    b6q1_03bba_odBoxOk 6
      ⟨3225, 3241, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_93 :
    b6q1_03bba_odBoxOk 6
      ⟨3241, 3257, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_94 :
    b6q1_03bba_odBoxOk 6
      ⟨3257, 3273, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_95 :
    b6q1_03bba_odBoxOk 6
      ⟨3273, 3289, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_96 :
    b6q1_03bba_odBoxOk 6
      ⟨3289, 3305, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_97 :
    b6q1_03bba_odBoxOk 6
      ⟨3305, 3321, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_98 :
    b6q1_03bba_odBoxOk 6
      ⟨3321, 3353, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_99 :
    b6q1_03bba_odBoxOk 6
      ⟨3353, 3385, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_100 :
    b6q1_03bba_odBoxOk 6
      ⟨3385, 3417, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_101 :
    b6q1_03bba_odBoxOk 6
      ⟨3417, 3449, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_102 :
    b6q1_03bba_odBoxOk 6
      ⟨3449, 3481, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_103 :
    b6q1_03bba_odBoxOk 6
      ⟨3481, 3513, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_104 :
    b6q1_03bba_odBoxOk 6
      ⟨3513, 3545, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_105 :
    b6q1_03bba_odBoxOk 6
      ⟨3545, 3577, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_106 :
    b6q1_03bba_odBoxOk 6
      ⟨3577, 3609, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_107 :
    b6q1_03bba_odBoxOk 6
      ⟨3609, 3673, 256, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_108 :
    b6q1_03bba_odBoxOk 6
      ⟨3673, 3737, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_109 :
    b6q1_03bba_odBoxOk 6
      ⟨3737, 3801, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_110 :
    b6q1_03bba_odBoxOk 6
      ⟨3801, 3865, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_111 :
    b6q1_03bba_odBoxOk 6
      ⟨3865, 3929, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_112 :
    b6q1_03bba_odBoxOk 6
      ⟨3929, 3993, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_113 :
    b6q1_03bba_odBoxOk 6
      ⟨3993, 4057, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_114 :
    b6q1_03bba_odBoxOk 6
      ⟨4057, 4121, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_115 :
    b6q1_03bba_odBoxOk 6
      ⟨4121, 4185, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_116 :
    b6q1_03bba_odBoxOk 6
      ⟨4185, 4249, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_117 :
    b6q1_03bba_odBoxOk 6
      ⟨4249, 4313, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_118 :
    b6q1_03bba_odBoxOk 6
      ⟨4313, 4441, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_119 :
    b6q1_03bba_odBoxOk 6
      ⟨4441, 4569, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_120 :
    b6q1_03bba_odBoxOk 6
      ⟨4569, 4697, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_121 :
    b6q1_03bba_odBoxOk 6
      ⟨4697, 4825, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_122 :
    b6q1_03bba_odBoxOk 6
      ⟨4825, 4953, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_123 :
    b6q1_03bba_odBoxOk 6
      ⟨4953, 5081, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_124 :
    b6q1_03bba_odBoxOk 6
      ⟨5081, 5209, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_125 :
    b6q1_03bba_odBoxOk 6
      ⟨5209, 5337, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_126 :
    b6q1_03bba_odBoxOk 6
      ⟨5337, 5465, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_127 :
    b6q1_03bba_odBoxOk 6
      ⟨5465, 5593, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_128 :
    b6q1_03bba_odBoxOk 6
      ⟨5593, 5721, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_129 :
    b6q1_03bba_odBoxOk 6
      ⟨5721, 5849, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_130 :
    b6q1_03bba_odBoxOk 6
      ⟨5849, 5977, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_131 :
    b6q1_03bba_odBoxOk 6
      ⟨5977, 6233, 256, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_132 :
    b6q1_03bba_odBoxOk 6
      ⟨6233, 6489, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_133 :
    b6q1_03bba_odBoxOk 6
      ⟨6489, 6745, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_134 :
    b6q1_03bba_odBoxOk 6
      ⟨6745, 7001, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_135 :
    b6q1_03bba_odBoxOk 6
      ⟨7001, 7257, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_136 :
    b6q1_03bba_odBoxOk 6
      ⟨7257, 7513, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_137 :
    b6q1_03bba_odBoxOk 6
      ⟨7513, 7769, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_138 :
    b6q1_03bba_odBoxOk 6
      ⟨7769, 8025, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_139 :
    b6q1_03bba_odBoxOk 6
      ⟨8025, 8281, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_140 :
    b6q1_03bba_odBoxOk 6
      ⟨8281, 8537, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_141 :
    b6q1_03bba_odBoxOk 6
      ⟨8537, 8793, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_142 :
    b6q1_03bba_odBoxOk 6
      ⟨8793, 9049, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_143 :
    b6q1_03bba_odBoxOk 6
      ⟨9049, 9305, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_144 :
    b6q1_03bba_odBoxOk 6
      ⟨9305, 9561, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_145 :
    b6q1_03bba_odBoxOk 6
      ⟨9561, 10073, 256, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_146 :
    b6q1_03bba_odBoxOk 6
      ⟨10073, 10585, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_147 :
    b6q1_03bba_odBoxOk 6
      ⟨10585, 11097, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_148 :
    b6q1_03bba_odBoxOk 6
      ⟨11097, 11609, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_149 :
    b6q1_03bba_odBoxOk 6
      ⟨23218, 23897, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_150 :
    b6q1_03bba_odBoxOk 6
      ⟨23897, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 6
      48 1
      2769 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 6
      48 1
      7 1 (b6q1_03bba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_59 <|
  hr
private theorem b6q1_03bba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 6
      48 1
      4569 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 6
      48 1
      2769 256 (b6q1_03bba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_119 <|
  hr
private theorem b6q1_03bba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 6
      48 1
      4569 256 b6q1_03bba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od6_150 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03bba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 6
      48 1
      7 1 b6q1_03bba_od6_boxes = true :=
  b6q1_03bba_od6_ok_s0 <|
  b6q1_03bba_od6_ok_s1 <|
  b6q1_03bba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
