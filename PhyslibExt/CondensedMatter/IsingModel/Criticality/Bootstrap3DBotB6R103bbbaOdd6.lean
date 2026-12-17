/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.518225,0.518312]x[1.39725,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r1_03bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03bbba_od6_0 :
    b6r1_03bbba_odBoxOk 6
      ⟨112, 113, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_1 :
    b6r1_03bbba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_2 :
    b6r1_03bbba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_3 :
    b6r1_03bbba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_4 :
    b6r1_03bbba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_5 :
    b6r1_03bbba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_6 :
    b6r1_03bbba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_7 :
    b6r1_03bbba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_8 :
    b6r1_03bbba_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_9 :
    b6r1_03bbba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_10 :
    b6r1_03bbba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_11 :
    b6r1_03bbba_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_12 :
    b6r1_03bbba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_13 :
    b6r1_03bbba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_14 :
    b6r1_03bbba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_15 :
    b6r1_03bbba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_16 :
    b6r1_03bbba_odBoxOk 6
      ⟨250, 251, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_17 :
    b6r1_03bbba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_18 :
    b6r1_03bbba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_19 :
    b6r1_03bbba_odBoxOk 6
      ⟨504, 505, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_20 :
    b6r1_03bbba_odBoxOk 6
      ⟨1010, 1011, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_21 :
    b6r1_03bbba_odBoxOk 6
      ⟨1011, 1012, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_22 :
    b6r1_03bbba_odBoxOk 6
      ⟨1012, 1013, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_23 :
    b6r1_03bbba_odBoxOk 6
      ⟨1013, 1014, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_24 :
    b6r1_03bbba_odBoxOk 6
      ⟨2028, 2029, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_25 :
    b6r1_03bbba_odBoxOk 6
      ⟨2029, 2030, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_26 :
    b6r1_03bbba_odBoxOk 6
      ⟨2030, 2031, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_27 :
    b6r1_03bbba_odBoxOk 6
      ⟨2031, 2033, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_28 :
    b6r1_03bbba_odBoxOk 6
      ⟨2033, 2035, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_29 :
    b6r1_03bbba_odBoxOk 6
      ⟨2035, 2037, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_30 :
    b6r1_03bbba_odBoxOk 6
      ⟨2037, 2041, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_31 :
    b6r1_03bbba_odBoxOk 6
      ⟨2041, 2045, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_32 :
    b6r1_03bbba_odBoxOk 6
      ⟨2045, 2049, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_33 :
    b6r1_03bbba_odBoxOk 6
      ⟨2049, 2053, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_34 :
    b6r1_03bbba_odBoxOk 6
      ⟨2053, 2061, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_35 :
    b6r1_03bbba_odBoxOk 6
      ⟨2061, 2069, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_36 :
    b6r1_03bbba_odBoxOk 6
      ⟨2069, 2077, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_37 :
    b6r1_03bbba_odBoxOk 6
      ⟨2077, 2085, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_38 :
    b6r1_03bbba_odBoxOk 6
      ⟨2085, 2093, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_39 :
    b6r1_03bbba_odBoxOk 6
      ⟨2093, 2109, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_40 :
    b6r1_03bbba_odBoxOk 6
      ⟨2109, 2125, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_41 :
    b6r1_03bbba_odBoxOk 6
      ⟨2125, 2141, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_42 :
    b6r1_03bbba_odBoxOk 6
      ⟨2141, 2157, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_43 :
    b6r1_03bbba_odBoxOk 6
      ⟨2157, 2173, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_44 :
    b6r1_03bbba_odBoxOk 6
      ⟨2173, 2189, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_45 :
    b6r1_03bbba_odBoxOk 6
      ⟨2189, 2205, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_46 :
    b6r1_03bbba_odBoxOk 6
      ⟨2205, 2221, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_47 :
    b6r1_03bbba_odBoxOk 6
      ⟨2221, 2237, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_48 :
    b6r1_03bbba_odBoxOk 6
      ⟨2237, 2269, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_49 :
    b6r1_03bbba_odBoxOk 6
      ⟨2269, 2301, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_50 :
    b6r1_03bbba_odBoxOk 6
      ⟨2301, 2333, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_51 :
    b6r1_03bbba_odBoxOk 6
      ⟨2333, 2365, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_52 :
    b6r1_03bbba_odBoxOk 6
      ⟨2365, 2397, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_53 :
    b6r1_03bbba_odBoxOk 6
      ⟨2397, 2429, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_54 :
    b6r1_03bbba_odBoxOk 6
      ⟨2429, 2461, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_55 :
    b6r1_03bbba_odBoxOk 6
      ⟨2461, 2493, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_56 :
    b6r1_03bbba_odBoxOk 6
      ⟨2493, 2525, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_57 :
    b6r1_03bbba_odBoxOk 6
      ⟨2525, 2557, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_58 :
    b6r1_03bbba_odBoxOk 6
      ⟨2557, 2589, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_59 :
    b6r1_03bbba_odBoxOk 6
      ⟨2589, 2621, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_60 :
    b6r1_03bbba_odBoxOk 6
      ⟨2621, 2653, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_61 :
    b6r1_03bbba_odBoxOk 6
      ⟨2653, 2685, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_62 :
    b6r1_03bbba_odBoxOk 6
      ⟨2685, 2717, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_63 :
    b6r1_03bbba_odBoxOk 6
      ⟨2717, 2749, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_64 :
    b6r1_03bbba_odBoxOk 6
      ⟨2749, 2781, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_65 :
    b6r1_03bbba_odBoxOk 6
      ⟨2781, 2813, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_66 :
    b6r1_03bbba_odBoxOk 6
      ⟨2813, 2845, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_67 :
    b6r1_03bbba_odBoxOk 6
      ⟨2845, 2861, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_68 :
    b6r1_03bbba_odBoxOk 6
      ⟨2861, 2877, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_69 :
    b6r1_03bbba_odBoxOk 6
      ⟨2877, 2893, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_70 :
    b6r1_03bbba_odBoxOk 6
      ⟨2893, 2909, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_71 :
    b6r1_03bbba_odBoxOk 6
      ⟨2909, 2925, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_72 :
    b6r1_03bbba_odBoxOk 6
      ⟨2925, 2941, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_73 :
    b6r1_03bbba_odBoxOk 6
      ⟨2941, 2957, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_74 :
    b6r1_03bbba_odBoxOk 6
      ⟨2957, 2973, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_75 :
    b6r1_03bbba_odBoxOk 6
      ⟨2973, 2989, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_76 :
    b6r1_03bbba_odBoxOk 6
      ⟨2989, 3005, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_77 :
    b6r1_03bbba_odBoxOk 6
      ⟨3005, 3021, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_78 :
    b6r1_03bbba_odBoxOk 6
      ⟨3021, 3037, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_79 :
    b6r1_03bbba_odBoxOk 6
      ⟨3037, 3045, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_80 :
    b6r1_03bbba_odBoxOk 6
      ⟨3045, 3053, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_81 :
    b6r1_03bbba_odBoxOk 6
      ⟨3053, 3061, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_82 :
    b6r1_03bbba_odBoxOk 6
      ⟨3061, 3069, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_83 :
    b6r1_03bbba_odBoxOk 6
      ⟨3069, 3077, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_84 :
    b6r1_03bbba_odBoxOk 6
      ⟨3077, 3085, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_85 :
    b6r1_03bbba_odBoxOk 6
      ⟨3085, 3093, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_86 :
    b6r1_03bbba_odBoxOk 6
      ⟨3093, 3101, 256, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_87 :
    b6r1_03bbba_odBoxOk 6
      ⟨3101, 3105, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_88 :
    b6r1_03bbba_odBoxOk 6
      ⟨3105, 3109, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_89 :
    b6r1_03bbba_odBoxOk 6
      ⟨3109, 3113, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_90 :
    b6r1_03bbba_odBoxOk 6
      ⟨3113, 3117, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_91 :
    b6r1_03bbba_odBoxOk 6
      ⟨3117, 3121, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_92 :
    b6r1_03bbba_odBoxOk 6
      ⟨3121, 3125, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_93 :
    b6r1_03bbba_odBoxOk 6
      ⟨3125, 3129, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_94 :
    b6r1_03bbba_odBoxOk 6
      ⟨3129, 3133, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_95 :
    b6r1_03bbba_odBoxOk 6
      ⟨3133, 3137, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_96 :
    b6r1_03bbba_odBoxOk 6
      ⟨3137, 3141, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_97 :
    b6r1_03bbba_odBoxOk 6
      ⟨3141, 3145, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_98 :
    b6r1_03bbba_odBoxOk 6
      ⟨3145, 3153, 256, 36, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_99 :
    b6r1_03bbba_odBoxOk 6
      ⟨3153, 3161, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_100 :
    b6r1_03bbba_odBoxOk 6
      ⟨3161, 3169, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_101 :
    b6r1_03bbba_odBoxOk 6
      ⟨3169, 3177, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_102 :
    b6r1_03bbba_odBoxOk 6
      ⟨3177, 3185, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_103 :
    b6r1_03bbba_odBoxOk 6
      ⟨3185, 3193, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_104 :
    b6r1_03bbba_odBoxOk 6
      ⟨3193, 3201, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_105 :
    b6r1_03bbba_odBoxOk 6
      ⟨3201, 3217, 256, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_106 :
    b6r1_03bbba_odBoxOk 6
      ⟨3217, 3233, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_107 :
    b6r1_03bbba_odBoxOk 6
      ⟨3233, 3249, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_108 :
    b6r1_03bbba_odBoxOk 6
      ⟨3249, 3265, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_109 :
    b6r1_03bbba_odBoxOk 6
      ⟨3265, 3281, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_110 :
    b6r1_03bbba_odBoxOk 6
      ⟨3281, 3297, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_111 :
    b6r1_03bbba_odBoxOk 6
      ⟨3297, 3313, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_112 :
    b6r1_03bbba_odBoxOk 6
      ⟨3313, 3329, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_113 :
    b6r1_03bbba_odBoxOk 6
      ⟨3329, 3361, 256, 35, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_114 :
    b6r1_03bbba_odBoxOk 6
      ⟨3361, 3393, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_115 :
    b6r1_03bbba_odBoxOk 6
      ⟨3393, 3425, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_116 :
    b6r1_03bbba_odBoxOk 6
      ⟨3425, 3457, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_117 :
    b6r1_03bbba_odBoxOk 6
      ⟨3457, 3489, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_118 :
    b6r1_03bbba_odBoxOk 6
      ⟨3489, 3521, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_119 :
    b6r1_03bbba_odBoxOk 6
      ⟨3521, 3553, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_120 :
    b6r1_03bbba_odBoxOk 6
      ⟨3553, 3585, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_121 :
    b6r1_03bbba_odBoxOk 6
      ⟨3585, 3617, 256, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_122 :
    b6r1_03bbba_odBoxOk 6
      ⟨3617, 3649, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_123 :
    b6r1_03bbba_odBoxOk 6
      ⟨3649, 3713, 256, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_124 :
    b6r1_03bbba_odBoxOk 6
      ⟨3713, 3777, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_125 :
    b6r1_03bbba_odBoxOk 6
      ⟨3777, 3841, 256, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_126 :
    b6r1_03bbba_odBoxOk 6
      ⟨3841, 3905, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_127 :
    b6r1_03bbba_odBoxOk 6
      ⟨3905, 3969, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_128 :
    b6r1_03bbba_odBoxOk 6
      ⟨3969, 4033, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_129 :
    b6r1_03bbba_odBoxOk 6
      ⟨4033, 4097, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_130 :
    b6r1_03bbba_odBoxOk 6
      ⟨4097, 4161, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_131 :
    b6r1_03bbba_odBoxOk 6
      ⟨4161, 4225, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_132 :
    b6r1_03bbba_odBoxOk 6
      ⟨4225, 4289, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_133 :
    b6r1_03bbba_odBoxOk 6
      ⟨4289, 4353, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_134 :
    b6r1_03bbba_odBoxOk 6
      ⟨4353, 4417, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_135 :
    b6r1_03bbba_odBoxOk 6
      ⟨4417, 4545, 256, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_136 :
    b6r1_03bbba_odBoxOk 6
      ⟨4545, 4673, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_137 :
    b6r1_03bbba_odBoxOk 6
      ⟨4673, 4801, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_138 :
    b6r1_03bbba_odBoxOk 6
      ⟨4801, 4929, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_139 :
    b6r1_03bbba_odBoxOk 6
      ⟨4929, 5057, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_140 :
    b6r1_03bbba_odBoxOk 6
      ⟨5057, 5185, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_141 :
    b6r1_03bbba_odBoxOk 6
      ⟨5185, 5313, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_142 :
    b6r1_03bbba_odBoxOk 6
      ⟨5313, 5441, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_143 :
    b6r1_03bbba_odBoxOk 6
      ⟨5441, 5569, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_144 :
    b6r1_03bbba_odBoxOk 6
      ⟨5569, 5697, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_145 :
    b6r1_03bbba_odBoxOk 6
      ⟨5697, 5825, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_146 :
    b6r1_03bbba_odBoxOk 6
      ⟨5825, 5953, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_147 :
    b6r1_03bbba_odBoxOk 6
      ⟨5953, 6081, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_148 :
    b6r1_03bbba_odBoxOk 6
      ⟨6081, 6209, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_149 :
    b6r1_03bbba_odBoxOk 6
      ⟨6209, 6465, 256, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_150 :
    b6r1_03bbba_odBoxOk 6
      ⟨6465, 6721, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_151 :
    b6r1_03bbba_odBoxOk 6
      ⟨6721, 6977, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_152 :
    b6r1_03bbba_odBoxOk 6
      ⟨6977, 7233, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_153 :
    b6r1_03bbba_odBoxOk 6
      ⟨7233, 7489, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_154 :
    b6r1_03bbba_odBoxOk 6
      ⟨7489, 7745, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_155 :
    b6r1_03bbba_odBoxOk 6
      ⟨7745, 8001, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_156 :
    b6r1_03bbba_odBoxOk 6
      ⟨8001, 8257, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_157 :
    b6r1_03bbba_odBoxOk 6
      ⟨8257, 8513, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_158 :
    b6r1_03bbba_odBoxOk 6
      ⟨8513, 8769, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_159 :
    b6r1_03bbba_odBoxOk 6
      ⟨8769, 9025, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_160 :
    b6r1_03bbba_odBoxOk 6
      ⟨9025, 9281, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_161 :
    b6r1_03bbba_odBoxOk 6
      ⟨9281, 9537, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_162 :
    b6r1_03bbba_odBoxOk 6
      ⟨9537, 9793, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_163 :
    b6r1_03bbba_odBoxOk 6
      ⟨9793, 10049, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_164 :
    b6r1_03bbba_odBoxOk 6
      ⟨10049, 10561, 256, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_165 :
    b6r1_03bbba_odBoxOk 6
      ⟨10561, 11073, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_166 :
    b6r1_03bbba_odBoxOk 6
      ⟨11073, 11585, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_167 :
    b6r1_03bbba_odBoxOk 6
      ⟨23170, 23873, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_168 :
    b6r1_03bbba_odBoxOk 6
      ⟨23873, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 6
      48 1
      2621 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 6
      48 1
      7 1 (b6r1_03bbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_59 <|
  hr
private theorem b6r1_03bbba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 6
      48 1
      3553 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 6
      48 1
      2621 256 (b6r1_03bbba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_119 <|
  hr
private theorem b6r1_03bbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 6
      48 1
      3553 256 b6r1_03bbba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_od6_168 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_03bbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 6
      48 1
      7 1 b6r1_03bbba_od6_boxes = true :=
  b6r1_03bbba_od6_ok_s0 <|
  b6r1_03bbba_od6_ok_s1 <|
  b6r1_03bbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
