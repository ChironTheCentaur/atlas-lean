/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4CZ00Core

/-!
# Mixed Odd Chunk 6 for `[0.51735,0.5177]x[1.399,1.3991]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r4cz_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4cz_00_od6_0 :
    b6r4cz_00_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_1 :
    b6r4cz_00_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_2 :
    b6r4cz_00_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_3 :
    b6r4cz_00_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_4 :
    b6r4cz_00_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_5 :
    b6r4cz_00_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_6 :
    b6r4cz_00_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_7 :
    b6r4cz_00_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_8 :
    b6r4cz_00_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_9 :
    b6r4cz_00_odBoxOk 6
      ⟨121, 122, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_10 :
    b6r4cz_00_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_11 :
    b6r4cz_00_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_12 :
    b6r4cz_00_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_13 :
    b6r4cz_00_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_14 :
    b6r4cz_00_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_15 :
    b6r4cz_00_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_16 :
    b6r4cz_00_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_17 :
    b6r4cz_00_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_18 :
    b6r4cz_00_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_19 :
    b6r4cz_00_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_20 :
    b6r4cz_00_odBoxOk 6
      ⟨505, 506, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_21 :
    b6r4cz_00_odBoxOk 6
      ⟨1012, 1013, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_22 :
    b6r4cz_00_odBoxOk 6
      ⟨1013, 1014, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_23 :
    b6r4cz_00_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_24 :
    b6r4cz_00_odBoxOk 6
      ⟨1015, 1016, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_25 :
    b6r4cz_00_odBoxOk 6
      ⟨2032, 2033, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_26 :
    b6r4cz_00_odBoxOk 6
      ⟨2033, 2034, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_27 :
    b6r4cz_00_odBoxOk 6
      ⟨2034, 2035, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_28 :
    b6r4cz_00_odBoxOk 6
      ⟨4070, 4071, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_29 :
    b6r4cz_00_odBoxOk 6
      ⟨4071, 4072, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_30 :
    b6r4cz_00_odBoxOk 6
      ⟨4072, 4073, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_31 :
    b6r4cz_00_odBoxOk 6
      ⟨4073, 4074, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_32 :
    b6r4cz_00_odBoxOk 6
      ⟨2037, 2038, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_33 :
    b6r4cz_00_odBoxOk 6
      ⟨2038, 2039, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_34 :
    b6r4cz_00_odBoxOk 6
      ⟨2039, 2041, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_35 :
    b6r4cz_00_odBoxOk 6
      ⟨2041, 2043, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_36 :
    b6r4cz_00_odBoxOk 6
      ⟨2043, 2045, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_37 :
    b6r4cz_00_odBoxOk 6
      ⟨2045, 2049, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_38 :
    b6r4cz_00_odBoxOk 6
      ⟨2049, 2053, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_39 :
    b6r4cz_00_odBoxOk 6
      ⟨2053, 2057, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_40 :
    b6r4cz_00_odBoxOk 6
      ⟨2057, 2061, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_41 :
    b6r4cz_00_odBoxOk 6
      ⟨2061, 2069, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_42 :
    b6r4cz_00_odBoxOk 6
      ⟨2069, 2077, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_43 :
    b6r4cz_00_odBoxOk 6
      ⟨2077, 2085, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_44 :
    b6r4cz_00_odBoxOk 6
      ⟨2085, 2093, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_45 :
    b6r4cz_00_odBoxOk 6
      ⟨2093, 2101, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_46 :
    b6r4cz_00_odBoxOk 6
      ⟨2101, 2109, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_47 :
    b6r4cz_00_odBoxOk 6
      ⟨2109, 2125, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_48 :
    b6r4cz_00_odBoxOk 6
      ⟨2125, 2141, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_49 :
    b6r4cz_00_odBoxOk 6
      ⟨2141, 2157, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_50 :
    b6r4cz_00_odBoxOk 6
      ⟨2157, 2173, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_51 :
    b6r4cz_00_odBoxOk 6
      ⟨2173, 2189, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_52 :
    b6r4cz_00_odBoxOk 6
      ⟨2189, 2205, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_53 :
    b6r4cz_00_odBoxOk 6
      ⟨2205, 2221, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_54 :
    b6r4cz_00_odBoxOk 6
      ⟨2221, 2237, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_55 :
    b6r4cz_00_odBoxOk 6
      ⟨2237, 2253, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_56 :
    b6r4cz_00_odBoxOk 6
      ⟨2253, 2269, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_57 :
    b6r4cz_00_odBoxOk 6
      ⟨2269, 2285, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_58 :
    b6r4cz_00_odBoxOk 6
      ⟨2285, 2301, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_59 :
    b6r4cz_00_odBoxOk 6
      ⟨2301, 2317, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_60 :
    b6r4cz_00_odBoxOk 6
      ⟨2317, 2349, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_61 :
    b6r4cz_00_odBoxOk 6
      ⟨2349, 2381, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_62 :
    b6r4cz_00_odBoxOk 6
      ⟨2381, 2413, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_63 :
    b6r4cz_00_odBoxOk 6
      ⟨2413, 2445, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_64 :
    b6r4cz_00_odBoxOk 6
      ⟨2445, 2477, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_65 :
    b6r4cz_00_odBoxOk 6
      ⟨2477, 2509, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_66 :
    b6r4cz_00_odBoxOk 6
      ⟨2509, 2541, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_67 :
    b6r4cz_00_odBoxOk 6
      ⟨2541, 2573, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_68 :
    b6r4cz_00_odBoxOk 6
      ⟨2573, 2605, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_69 :
    b6r4cz_00_odBoxOk 6
      ⟨2605, 2637, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_70 :
    b6r4cz_00_odBoxOk 6
      ⟨2637, 2669, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_71 :
    b6r4cz_00_odBoxOk 6
      ⟨2669, 2685, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_72 :
    b6r4cz_00_odBoxOk 6
      ⟨2685, 2701, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_73 :
    b6r4cz_00_odBoxOk 6
      ⟨2701, 2717, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_74 :
    b6r4cz_00_odBoxOk 6
      ⟨2717, 2733, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_75 :
    b6r4cz_00_odBoxOk 6
      ⟨2733, 2749, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_76 :
    b6r4cz_00_odBoxOk 6
      ⟨2749, 2765, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_77 :
    b6r4cz_00_odBoxOk 6
      ⟨2765, 2781, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_78 :
    b6r4cz_00_odBoxOk 6
      ⟨2781, 2797, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_79 :
    b6r4cz_00_odBoxOk 6
      ⟨2797, 2813, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_80 :
    b6r4cz_00_odBoxOk 6
      ⟨2813, 2829, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_81 :
    b6r4cz_00_odBoxOk 6
      ⟨2829, 2845, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_82 :
    b6r4cz_00_odBoxOk 6
      ⟨2845, 2861, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_83 :
    b6r4cz_00_odBoxOk 6
      ⟨2861, 2877, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_84 :
    b6r4cz_00_odBoxOk 6
      ⟨2877, 2893, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_85 :
    b6r4cz_00_odBoxOk 6
      ⟨2893, 2909, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_86 :
    b6r4cz_00_odBoxOk 6
      ⟨2909, 2925, 256, 37, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_87 :
    b6r4cz_00_odBoxOk 6
      ⟨2925, 2933, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_88 :
    b6r4cz_00_odBoxOk 6
      ⟨2933, 2941, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_89 :
    b6r4cz_00_odBoxOk 6
      ⟨2941, 2949, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_90 :
    b6r4cz_00_odBoxOk 6
      ⟨2949, 2957, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_91 :
    b6r4cz_00_odBoxOk 6
      ⟨2957, 2965, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_92 :
    b6r4cz_00_odBoxOk 6
      ⟨2965, 2973, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_93 :
    b6r4cz_00_odBoxOk 6
      ⟨2973, 2981, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_94 :
    b6r4cz_00_odBoxOk 6
      ⟨2981, 2989, 256, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_95 :
    b6r4cz_00_odBoxOk 6
      ⟨2989, 2993, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_96 :
    b6r4cz_00_odBoxOk 6
      ⟨2993, 2997, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_97 :
    b6r4cz_00_odBoxOk 6
      ⟨2997, 3001, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_98 :
    b6r4cz_00_odBoxOk 6
      ⟨3001, 3005, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_99 :
    b6r4cz_00_odBoxOk 6
      ⟨3005, 3009, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_100 :
    b6r4cz_00_odBoxOk 6
      ⟨3009, 3013, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_101 :
    b6r4cz_00_odBoxOk 6
      ⟨3013, 3017, 256, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_102 :
    b6r4cz_00_odBoxOk 6
      ⟨3017, 3021, 256, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_103 :
    b6r4cz_00_odBoxOk 6
      ⟨3021, 3025, 256, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_104 :
    b6r4cz_00_odBoxOk 6
      ⟨3025, 3029, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_105 :
    b6r4cz_00_odBoxOk 6
      ⟨3029, 3033, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_106 :
    b6r4cz_00_odBoxOk 6
      ⟨3033, 3037, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_107 :
    b6r4cz_00_odBoxOk 6
      ⟨3037, 3041, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_108 :
    b6r4cz_00_odBoxOk 6
      ⟨3041, 3045, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_109 :
    b6r4cz_00_odBoxOk 6
      ⟨3045, 3049, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_110 :
    b6r4cz_00_odBoxOk 6
      ⟨3049, 3057, 256, 37, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_111 :
    b6r4cz_00_odBoxOk 6
      ⟨3057, 3065, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_112 :
    b6r4cz_00_odBoxOk 6
      ⟨3065, 3073, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_113 :
    b6r4cz_00_odBoxOk 6
      ⟨3073, 3081, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_114 :
    b6r4cz_00_odBoxOk 6
      ⟨3081, 3089, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_115 :
    b6r4cz_00_odBoxOk 6
      ⟨3089, 3097, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_116 :
    b6r4cz_00_odBoxOk 6
      ⟨3097, 3105, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_117 :
    b6r4cz_00_odBoxOk 6
      ⟨3105, 3113, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_118 :
    b6r4cz_00_odBoxOk 6
      ⟨3113, 3129, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_119 :
    b6r4cz_00_odBoxOk 6
      ⟨3129, 3145, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_120 :
    b6r4cz_00_odBoxOk 6
      ⟨3145, 3161, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_121 :
    b6r4cz_00_odBoxOk 6
      ⟨3161, 3177, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_122 :
    b6r4cz_00_odBoxOk 6
      ⟨3177, 3193, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_123 :
    b6r4cz_00_odBoxOk 6
      ⟨3193, 3209, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_124 :
    b6r4cz_00_odBoxOk 6
      ⟨3209, 3225, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_125 :
    b6r4cz_00_odBoxOk 6
      ⟨3225, 3241, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_126 :
    b6r4cz_00_odBoxOk 6
      ⟨3241, 3257, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_127 :
    b6r4cz_00_odBoxOk 6
      ⟨3257, 3289, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_128 :
    b6r4cz_00_odBoxOk 6
      ⟨3289, 3321, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_129 :
    b6r4cz_00_odBoxOk 6
      ⟨3321, 3353, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_130 :
    b6r4cz_00_odBoxOk 6
      ⟨3353, 3385, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_131 :
    b6r4cz_00_odBoxOk 6
      ⟨3385, 3417, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_132 :
    b6r4cz_00_odBoxOk 6
      ⟨3417, 3449, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_133 :
    b6r4cz_00_odBoxOk 6
      ⟨3449, 3481, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_134 :
    b6r4cz_00_odBoxOk 6
      ⟨3481, 3513, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_135 :
    b6r4cz_00_odBoxOk 6
      ⟨3513, 3545, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_136 :
    b6r4cz_00_odBoxOk 6
      ⟨3545, 3577, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_137 :
    b6r4cz_00_odBoxOk 6
      ⟨3577, 3609, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_138 :
    b6r4cz_00_odBoxOk 6
      ⟨3609, 3673, 256, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_139 :
    b6r4cz_00_odBoxOk 6
      ⟨3673, 3737, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_140 :
    b6r4cz_00_odBoxOk 6
      ⟨3737, 3801, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_141 :
    b6r4cz_00_odBoxOk 6
      ⟨3801, 3865, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_142 :
    b6r4cz_00_odBoxOk 6
      ⟨3865, 3929, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_143 :
    b6r4cz_00_odBoxOk 6
      ⟨3929, 3993, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_144 :
    b6r4cz_00_odBoxOk 6
      ⟨3993, 4057, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_145 :
    b6r4cz_00_odBoxOk 6
      ⟨4057, 4121, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_146 :
    b6r4cz_00_odBoxOk 6
      ⟨4121, 4185, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_147 :
    b6r4cz_00_odBoxOk 6
      ⟨4185, 4249, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_148 :
    b6r4cz_00_odBoxOk 6
      ⟨4249, 4313, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_149 :
    b6r4cz_00_odBoxOk 6
      ⟨4313, 4377, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_150 :
    b6r4cz_00_odBoxOk 6
      ⟨4377, 4441, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_151 :
    b6r4cz_00_odBoxOk 6
      ⟨4441, 4569, 256, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_152 :
    b6r4cz_00_odBoxOk 6
      ⟨4569, 4697, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_153 :
    b6r4cz_00_odBoxOk 6
      ⟨4697, 4825, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_154 :
    b6r4cz_00_odBoxOk 6
      ⟨4825, 4953, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_155 :
    b6r4cz_00_odBoxOk 6
      ⟨4953, 5081, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_156 :
    b6r4cz_00_odBoxOk 6
      ⟨5081, 5209, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_157 :
    b6r4cz_00_odBoxOk 6
      ⟨5209, 5337, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_158 :
    b6r4cz_00_odBoxOk 6
      ⟨5337, 5465, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_159 :
    b6r4cz_00_odBoxOk 6
      ⟨5465, 5593, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_160 :
    b6r4cz_00_odBoxOk 6
      ⟨5593, 5721, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_161 :
    b6r4cz_00_odBoxOk 6
      ⟨5721, 5849, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_162 :
    b6r4cz_00_odBoxOk 6
      ⟨5849, 5977, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_163 :
    b6r4cz_00_odBoxOk 6
      ⟨5977, 6105, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_164 :
    b6r4cz_00_odBoxOk 6
      ⟨6105, 6233, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_165 :
    b6r4cz_00_odBoxOk 6
      ⟨6233, 6361, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_166 :
    b6r4cz_00_odBoxOk 6
      ⟨6361, 6489, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_167 :
    b6r4cz_00_odBoxOk 6
      ⟨6489, 6745, 256, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_168 :
    b6r4cz_00_odBoxOk 6
      ⟨6745, 7001, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_169 :
    b6r4cz_00_odBoxOk 6
      ⟨7001, 7257, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_170 :
    b6r4cz_00_odBoxOk 6
      ⟨7257, 7513, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_171 :
    b6r4cz_00_odBoxOk 6
      ⟨7513, 7769, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_172 :
    b6r4cz_00_odBoxOk 6
      ⟨7769, 8025, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_173 :
    b6r4cz_00_odBoxOk 6
      ⟨8025, 8281, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_174 :
    b6r4cz_00_odBoxOk 6
      ⟨8281, 8537, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_175 :
    b6r4cz_00_odBoxOk 6
      ⟨8537, 8793, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_176 :
    b6r4cz_00_odBoxOk 6
      ⟨8793, 9049, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_177 :
    b6r4cz_00_odBoxOk 6
      ⟨9049, 9305, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_178 :
    b6r4cz_00_odBoxOk 6
      ⟨9305, 9561, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_179 :
    b6r4cz_00_odBoxOk 6
      ⟨9561, 9817, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_180 :
    b6r4cz_00_odBoxOk 6
      ⟨9817, 10073, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_181 :
    b6r4cz_00_odBoxOk 6
      ⟨10073, 10329, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_182 :
    b6r4cz_00_odBoxOk 6
      ⟨10329, 10585, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_183 :
    b6r4cz_00_odBoxOk 6
      ⟨10585, 10841, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_184 :
    b6r4cz_00_odBoxOk 6
      ⟨10841, 11353, 256, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_185 :
    b6r4cz_00_odBoxOk 6
      ⟨22706, 23641, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_186 :
    b6r4cz_00_odBoxOk 6
      ⟨23641, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 6
      48 1
      2317 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 6
      48 1
      7 1 (b6r4cz_00_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_59 <|
  hr
private theorem b6r4cz_00_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 6
      48 1
      3145 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 6
      48 1
      2317 256 (b6r4cz_00_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_119 <|
  hr
private theorem b6r4cz_00_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 6
      48 1
      9817 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 6
      48 1
      3145 256 (b6r4cz_00_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_179 <|
  hr
private theorem b6r4cz_00_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 6
      48 1
      9817 256 b6r4cz_00_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od6_186 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4cz_00_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 6
      48 1
      7 1 b6r4cz_00_od6_boxes = true :=
  b6r4cz_00_od6_ok_s0 <|
  b6r4cz_00_od6_ok_s1 <|
  b6r4cz_00_od6_ok_s2 <|
  b6r4cz_00_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
