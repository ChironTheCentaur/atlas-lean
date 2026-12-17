/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.517613,0.517656]x[1.3993,1.3994]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r5c_03bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_03bbba_od6_0 :
    b6r5c_03bbba_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_1 :
    b6r5c_03bbba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_2 :
    b6r5c_03bbba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_3 :
    b6r5c_03bbba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_4 :
    b6r5c_03bbba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_5 :
    b6r5c_03bbba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_6 :
    b6r5c_03bbba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_7 :
    b6r5c_03bbba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_8 :
    b6r5c_03bbba_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_9 :
    b6r5c_03bbba_odBoxOk 6
      ⟨121, 122, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_10 :
    b6r5c_03bbba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_11 :
    b6r5c_03bbba_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_12 :
    b6r5c_03bbba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_13 :
    b6r5c_03bbba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_14 :
    b6r5c_03bbba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_15 :
    b6r5c_03bbba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_16 :
    b6r5c_03bbba_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_17 :
    b6r5c_03bbba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_18 :
    b6r5c_03bbba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_19 :
    b6r5c_03bbba_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_20 :
    b6r5c_03bbba_odBoxOk 6
      ⟨505, 506, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_21 :
    b6r5c_03bbba_odBoxOk 6
      ⟨1012, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_22 :
    b6r5c_03bbba_odBoxOk 6
      ⟨1013, 1014, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_23 :
    b6r5c_03bbba_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_24 :
    b6r5c_03bbba_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_25 :
    b6r5c_03bbba_odBoxOk 6
      ⟨1016, 1017, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_26 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2034, 2035, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_27 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2035, 2036, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_28 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2036, 2037, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_29 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2037, 2038, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_30 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2038, 2039, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_31 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2039, 2041, 256, 41, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_32 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2041, 2043, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_33 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2043, 2045, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_34 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2045, 2047, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_35 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2047, 2051, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_36 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2051, 2055, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_37 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2055, 2059, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_38 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2059, 2063, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_39 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2063, 2071, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_40 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2071, 2079, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_41 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2079, 2087, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_42 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2087, 2095, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_43 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2095, 2103, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_44 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2103, 2111, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_45 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2111, 2119, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_46 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2119, 2135, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_47 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2135, 2151, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_48 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2151, 2167, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_49 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2167, 2183, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_50 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2183, 2199, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_51 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2199, 2215, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_52 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2215, 2231, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_53 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2231, 2247, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_54 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2247, 2263, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_55 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2263, 2279, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_56 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2279, 2295, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_57 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2295, 2311, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_58 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2311, 2327, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_59 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2327, 2343, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_60 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2343, 2359, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_61 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2359, 2375, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_62 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2375, 2407, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_63 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2407, 2439, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_64 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2439, 2471, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_65 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2471, 2503, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_66 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2503, 2535, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_67 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2535, 2567, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_68 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2567, 2599, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_69 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2599, 2615, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_70 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2615, 2631, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_71 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2631, 2647, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_72 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2647, 2663, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_73 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2663, 2679, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_74 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2679, 2695, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_75 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2695, 2711, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_76 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2711, 2727, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_77 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2727, 2743, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_78 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2743, 2759, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_79 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2759, 2775, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_80 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2775, 2791, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_81 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2791, 2807, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_82 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2807, 2823, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_83 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2823, 2839, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_84 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2839, 2855, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_85 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2855, 2871, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_86 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2871, 2879, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_87 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2879, 2887, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_88 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2887, 2895, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_89 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2895, 2903, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_90 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2903, 2911, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_91 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2911, 2919, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_92 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2919, 2927, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_93 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2927, 2935, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_94 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2935, 2943, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_95 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2943, 2951, 256, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_96 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2951, 2955, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_97 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2955, 2959, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_98 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2959, 2963, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_99 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2963, 2967, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_100 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2967, 2971, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_101 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2971, 2975, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_102 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2975, 2979, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_103 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2979, 2983, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_104 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2983, 2987, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_105 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2987, 2991, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_106 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2991, 2995, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_107 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2995, 2999, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_108 :
    b6r5c_03bbba_odBoxOk 6
      ⟨2999, 3003, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_109 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3003, 3007, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_110 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3007, 3011, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_111 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3011, 3019, 256, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_112 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3019, 3027, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_113 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3027, 3035, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_114 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3035, 3043, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_115 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3043, 3051, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_116 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3051, 3059, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_117 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3059, 3067, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_118 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3067, 3075, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_119 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3075, 3091, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_120 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3091, 3107, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_121 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3107, 3123, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_122 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3123, 3139, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_123 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3139, 3155, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_124 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3155, 3171, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_125 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3171, 3187, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_126 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3187, 3203, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_127 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3203, 3219, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_128 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3219, 3251, 256, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_129 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3251, 3283, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_130 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3283, 3315, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_131 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3315, 3347, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_132 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3347, 3379, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_133 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3379, 3411, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_134 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3411, 3443, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_135 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3443, 3475, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_136 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3475, 3507, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_137 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3507, 3539, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_138 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3539, 3571, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_139 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3571, 3603, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_140 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3603, 3667, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_141 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3667, 3731, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_142 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3731, 3795, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_143 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3795, 3859, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_144 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3859, 3923, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_145 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3923, 3987, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_146 :
    b6r5c_03bbba_odBoxOk 6
      ⟨3987, 4051, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_147 :
    b6r5c_03bbba_odBoxOk 6
      ⟨4051, 4115, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_148 :
    b6r5c_03bbba_odBoxOk 6
      ⟨4115, 4179, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_149 :
    b6r5c_03bbba_odBoxOk 6
      ⟨4179, 4243, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_150 :
    b6r5c_03bbba_odBoxOk 6
      ⟨4243, 4307, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_151 :
    b6r5c_03bbba_odBoxOk 6
      ⟨4307, 4371, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_152 :
    b6r5c_03bbba_odBoxOk 6
      ⟨4371, 4435, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_153 :
    b6r5c_03bbba_odBoxOk 6
      ⟨4435, 4563, 256, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_154 :
    b6r5c_03bbba_odBoxOk 6
      ⟨4563, 4691, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_155 :
    b6r5c_03bbba_odBoxOk 6
      ⟨4691, 4819, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_156 :
    b6r5c_03bbba_odBoxOk 6
      ⟨4819, 4947, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_157 :
    b6r5c_03bbba_odBoxOk 6
      ⟨4947, 5075, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_158 :
    b6r5c_03bbba_odBoxOk 6
      ⟨5075, 5203, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_159 :
    b6r5c_03bbba_odBoxOk 6
      ⟨5203, 5331, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_160 :
    b6r5c_03bbba_odBoxOk 6
      ⟨5331, 5459, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_161 :
    b6r5c_03bbba_odBoxOk 6
      ⟨5459, 5587, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_162 :
    b6r5c_03bbba_odBoxOk 6
      ⟨5587, 5715, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_163 :
    b6r5c_03bbba_odBoxOk 6
      ⟨5715, 5843, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_164 :
    b6r5c_03bbba_odBoxOk 6
      ⟨5843, 5971, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_165 :
    b6r5c_03bbba_odBoxOk 6
      ⟨5971, 6099, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_166 :
    b6r5c_03bbba_odBoxOk 6
      ⟨6099, 6227, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_167 :
    b6r5c_03bbba_odBoxOk 6
      ⟨6227, 6355, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_168 :
    b6r5c_03bbba_odBoxOk 6
      ⟨6355, 6611, 256, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_169 :
    b6r5c_03bbba_odBoxOk 6
      ⟨6611, 6867, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_170 :
    b6r5c_03bbba_odBoxOk 6
      ⟨6867, 7123, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_171 :
    b6r5c_03bbba_odBoxOk 6
      ⟨7123, 7379, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_172 :
    b6r5c_03bbba_odBoxOk 6
      ⟨7379, 7635, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_173 :
    b6r5c_03bbba_odBoxOk 6
      ⟨7635, 7891, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_174 :
    b6r5c_03bbba_odBoxOk 6
      ⟨7891, 8147, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_175 :
    b6r5c_03bbba_odBoxOk 6
      ⟨8147, 8403, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_176 :
    b6r5c_03bbba_odBoxOk 6
      ⟨8403, 8659, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_177 :
    b6r5c_03bbba_odBoxOk 6
      ⟨8659, 8915, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_178 :
    b6r5c_03bbba_odBoxOk 6
      ⟨8915, 9171, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_179 :
    b6r5c_03bbba_odBoxOk 6
      ⟨9171, 9427, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_180 :
    b6r5c_03bbba_odBoxOk 6
      ⟨9427, 9683, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_181 :
    b6r5c_03bbba_odBoxOk 6
      ⟨9683, 9939, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_182 :
    b6r5c_03bbba_odBoxOk 6
      ⟨9939, 10195, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_183 :
    b6r5c_03bbba_odBoxOk 6
      ⟨10195, 10451, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_184 :
    b6r5c_03bbba_odBoxOk 6
      ⟨10451, 10707, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_185 :
    b6r5c_03bbba_odBoxOk 6
      ⟨10707, 11219, 256, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_186 :
    b6r5c_03bbba_odBoxOk 6
      ⟨11219, 11731, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_187 :
    b6r5c_03bbba_odBoxOk 6
      ⟨11731, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 6
      48 1
      2343 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 6
      48 1
      7 1 (b6r5c_03bbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_59 <|
  hr
private theorem b6r5c_03bbba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 6
      48 1
      3091 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 6
      48 1
      2343 256 (b6r5c_03bbba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_119 <|
  hr
private theorem b6r5c_03bbba_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 6
      48 1
      9427 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 6
      48 1
      3091 256 (b6r5c_03bbba_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_179 <|
  hr
private theorem b6r5c_03bbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 6
      48 1
      9427 256 b6r5c_03bbba_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbba_od6_187 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5c_03bbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbba_pPos b6r5c_03bbba_pNeg b6r5c_03bbba_pPosCol b6r5c_03bbba_pNegCol
      82818 82825 223888 223904 160000 6
      48 1
      7 1 b6r5c_03bbba_od6_boxes = true :=
  b6r5c_03bbba_od6_ok_s0 <|
  b6r5c_03bbba_od6_ok_s1 <|
  b6r5c_03bbba_od6_ok_s2 <|
  b6r5c_03bbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
