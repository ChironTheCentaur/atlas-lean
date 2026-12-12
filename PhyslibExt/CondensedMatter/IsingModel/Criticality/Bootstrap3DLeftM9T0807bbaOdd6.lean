/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0807bbaCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.517]x[1.3995,1.39975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t08_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_07bba_od6_0 :
    m9t08_07bba_odBoxOk 6
      ⟨112, 113, 16, 53, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_1 :
    m9t08_07bba_odBoxOk 6
      ⟨113, 114, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_2 :
    m9t08_07bba_odBoxOk 6
      ⟨114, 115, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_3 :
    m9t08_07bba_odBoxOk 6
      ⟨115, 116, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_4 :
    m9t08_07bba_odBoxOk 6
      ⟨116, 117, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_5 :
    m9t08_07bba_odBoxOk 6
      ⟨117, 118, 16, 53, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_6 :
    m9t08_07bba_odBoxOk 6
      ⟨118, 119, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_7 :
    m9t08_07bba_odBoxOk 6
      ⟨119, 120, 16, 53, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_8 :
    m9t08_07bba_odBoxOk 6
      ⟨240, 241, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_9 :
    m9t08_07bba_odBoxOk 6
      ⟨241, 242, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_10 :
    m9t08_07bba_odBoxOk 6
      ⟨242, 243, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_11 :
    m9t08_07bba_odBoxOk 6
      ⟨243, 244, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_12 :
    m9t08_07bba_odBoxOk 6
      ⟨244, 245, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_13 :
    m9t08_07bba_odBoxOk 6
      ⟨245, 246, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_14 :
    m9t08_07bba_odBoxOk 6
      ⟨246, 247, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_15 :
    m9t08_07bba_odBoxOk 6
      ⟨247, 248, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_16 :
    m9t08_07bba_odBoxOk 6
      ⟨248, 249, 32, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_17 :
    m9t08_07bba_odBoxOk 6
      ⟨249, 250, 32, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_18 :
    m9t08_07bba_odBoxOk 6
      ⟨250, 251, 32, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_19 :
    m9t08_07bba_odBoxOk 6
      ⟨502, 503, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_20 :
    m9t08_07bba_odBoxOk 6
      ⟨503, 504, 64, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_21 :
    m9t08_07bba_odBoxOk 6
      ⟨504, 505, 64, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_22 :
    m9t08_07bba_odBoxOk 6
      ⟨505, 506, 64, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_23 :
    m9t08_07bba_odBoxOk 6
      ⟨506, 507, 64, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_24 :
    m9t08_07bba_odBoxOk 6
      ⟨1014, 1015, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_25 :
    m9t08_07bba_odBoxOk 6
      ⟨1015, 1016, 128, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_26 :
    m9t08_07bba_odBoxOk 6
      ⟨1016, 1017, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_27 :
    m9t08_07bba_odBoxOk 6
      ⟨2034, 2035, 256, 59, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_28 :
    m9t08_07bba_odBoxOk 6
      ⟨2035, 2036, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_29 :
    m9t08_07bba_odBoxOk 6
      ⟨2036, 2037, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_30 :
    m9t08_07bba_odBoxOk 6
      ⟨2037, 2038, 256, 59, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_31 :
    m9t08_07bba_odBoxOk 6
      ⟨2038, 2039, 256, 59, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_32 :
    m9t08_07bba_odBoxOk 6
      ⟨2039, 2040, 256, 59, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_33 :
    m9t08_07bba_odBoxOk 6
      ⟨2040, 2041, 256, 59, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_34 :
    m9t08_07bba_odBoxOk 6
      ⟨2041, 2042, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_35 :
    m9t08_07bba_odBoxOk 6
      ⟨2042, 2043, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_36 :
    m9t08_07bba_odBoxOk 6
      ⟨2043, 2045, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_37 :
    m9t08_07bba_odBoxOk 6
      ⟨2045, 2047, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_38 :
    m9t08_07bba_odBoxOk 6
      ⟨2047, 2049, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_39 :
    m9t08_07bba_odBoxOk 6
      ⟨2049, 2051, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_40 :
    m9t08_07bba_odBoxOk 6
      ⟨2051, 2055, 256, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_41 :
    m9t08_07bba_odBoxOk 6
      ⟨2055, 2059, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_42 :
    m9t08_07bba_odBoxOk 6
      ⟨2059, 2063, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_43 :
    m9t08_07bba_odBoxOk 6
      ⟨2063, 2067, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_44 :
    m9t08_07bba_odBoxOk 6
      ⟨2067, 2071, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_45 :
    m9t08_07bba_odBoxOk 6
      ⟨2071, 2079, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_46 :
    m9t08_07bba_odBoxOk 6
      ⟨2079, 2087, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_47 :
    m9t08_07bba_odBoxOk 6
      ⟨2087, 2095, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_48 :
    m9t08_07bba_odBoxOk 6
      ⟨2095, 2103, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_49 :
    m9t08_07bba_odBoxOk 6
      ⟨2103, 2111, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_50 :
    m9t08_07bba_odBoxOk 6
      ⟨2111, 2119, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_51 :
    m9t08_07bba_odBoxOk 6
      ⟨2119, 2127, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_52 :
    m9t08_07bba_odBoxOk 6
      ⟨2127, 2135, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_53 :
    m9t08_07bba_odBoxOk 6
      ⟨2135, 2151, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_54 :
    m9t08_07bba_odBoxOk 6
      ⟨2151, 2167, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_55 :
    m9t08_07bba_odBoxOk 6
      ⟨2167, 2183, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_56 :
    m9t08_07bba_odBoxOk 6
      ⟨2183, 2199, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_57 :
    m9t08_07bba_odBoxOk 6
      ⟨2199, 2215, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_58 :
    m9t08_07bba_odBoxOk 6
      ⟨2215, 2231, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_59 :
    m9t08_07bba_odBoxOk 6
      ⟨2231, 2247, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_60 :
    m9t08_07bba_odBoxOk 6
      ⟨2247, 2263, 256, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_61 :
    m9t08_07bba_odBoxOk 6
      ⟨2263, 2279, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_62 :
    m9t08_07bba_odBoxOk 6
      ⟨2279, 2295, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_63 :
    m9t08_07bba_odBoxOk 6
      ⟨2295, 2311, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_64 :
    m9t08_07bba_odBoxOk 6
      ⟨2311, 2327, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_65 :
    m9t08_07bba_odBoxOk 6
      ⟨2327, 2343, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_66 :
    m9t08_07bba_odBoxOk 6
      ⟨2343, 2359, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_67 :
    m9t08_07bba_odBoxOk 6
      ⟨2359, 2375, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_68 :
    m9t08_07bba_odBoxOk 6
      ⟨2375, 2391, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_69 :
    m9t08_07bba_odBoxOk 6
      ⟨2391, 2407, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_70 :
    m9t08_07bba_odBoxOk 6
      ⟨2407, 2423, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_71 :
    m9t08_07bba_odBoxOk 6
      ⟨2423, 2439, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_72 :
    m9t08_07bba_odBoxOk 6
      ⟨2439, 2455, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_73 :
    m9t08_07bba_odBoxOk 6
      ⟨2455, 2471, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_74 :
    m9t08_07bba_odBoxOk 6
      ⟨2471, 2487, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_75 :
    m9t08_07bba_odBoxOk 6
      ⟨2487, 2503, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_76 :
    m9t08_07bba_odBoxOk 6
      ⟨2503, 2519, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_77 :
    m9t08_07bba_odBoxOk 6
      ⟨2519, 2535, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_78 :
    m9t08_07bba_odBoxOk 6
      ⟨2535, 2551, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_79 :
    m9t08_07bba_odBoxOk 6
      ⟨2551, 2567, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_80 :
    m9t08_07bba_odBoxOk 6
      ⟨2567, 2583, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_81 :
    m9t08_07bba_odBoxOk 6
      ⟨2583, 2599, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_82 :
    m9t08_07bba_odBoxOk 6
      ⟨2599, 2615, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_83 :
    m9t08_07bba_odBoxOk 6
      ⟨2615, 2631, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_84 :
    m9t08_07bba_odBoxOk 6
      ⟨2631, 2647, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_85 :
    m9t08_07bba_odBoxOk 6
      ⟨2647, 2663, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_86 :
    m9t08_07bba_odBoxOk 6
      ⟨2663, 2679, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_87 :
    m9t08_07bba_odBoxOk 6
      ⟨2679, 2695, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_88 :
    m9t08_07bba_odBoxOk 6
      ⟨2695, 2711, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_89 :
    m9t08_07bba_odBoxOk 6
      ⟨2711, 2727, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_90 :
    m9t08_07bba_odBoxOk 6
      ⟨2727, 2743, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_91 :
    m9t08_07bba_odBoxOk 6
      ⟨2743, 2759, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_92 :
    m9t08_07bba_odBoxOk 6
      ⟨2759, 2775, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_93 :
    m9t08_07bba_odBoxOk 6
      ⟨2775, 2791, 256, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_94 :
    m9t08_07bba_odBoxOk 6
      ⟨2791, 2799, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_95 :
    m9t08_07bba_odBoxOk 6
      ⟨2799, 2807, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_96 :
    m9t08_07bba_odBoxOk 6
      ⟨2807, 2815, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_97 :
    m9t08_07bba_odBoxOk 6
      ⟨2815, 2823, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_98 :
    m9t08_07bba_odBoxOk 6
      ⟨2823, 2831, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_99 :
    m9t08_07bba_odBoxOk 6
      ⟨2831, 2839, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_100 :
    m9t08_07bba_odBoxOk 6
      ⟨2839, 2847, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_101 :
    m9t08_07bba_odBoxOk 6
      ⟨2847, 2855, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_102 :
    m9t08_07bba_odBoxOk 6
      ⟨2855, 2863, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_103 :
    m9t08_07bba_odBoxOk 6
      ⟨2863, 2871, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_104 :
    m9t08_07bba_odBoxOk 6
      ⟨2871, 2879, 256, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_105 :
    m9t08_07bba_odBoxOk 6
      ⟨2879, 2883, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_106 :
    m9t08_07bba_odBoxOk 6
      ⟨2883, 2887, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_107 :
    m9t08_07bba_odBoxOk 6
      ⟨2887, 2891, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_108 :
    m9t08_07bba_odBoxOk 6
      ⟨2891, 2895, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_109 :
    m9t08_07bba_odBoxOk 6
      ⟨2895, 2899, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_110 :
    m9t08_07bba_odBoxOk 6
      ⟨2899, 2903, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_111 :
    m9t08_07bba_odBoxOk 6
      ⟨2903, 2907, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_112 :
    m9t08_07bba_odBoxOk 6
      ⟨2907, 2911, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_113 :
    m9t08_07bba_odBoxOk 6
      ⟨2911, 2915, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_114 :
    m9t08_07bba_odBoxOk 6
      ⟨2915, 2919, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_115 :
    m9t08_07bba_odBoxOk 6
      ⟨2919, 2923, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_116 :
    m9t08_07bba_odBoxOk 6
      ⟨2923, 2927, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_117 :
    m9t08_07bba_odBoxOk 6
      ⟨2927, 2935, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_118 :
    m9t08_07bba_odBoxOk 6
      ⟨2935, 2943, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_119 :
    m9t08_07bba_odBoxOk 6
      ⟨2943, 2951, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_120 :
    m9t08_07bba_odBoxOk 6
      ⟨2951, 2959, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_121 :
    m9t08_07bba_odBoxOk 6
      ⟨2959, 2967, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_122 :
    m9t08_07bba_odBoxOk 6
      ⟨2967, 2975, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_123 :
    m9t08_07bba_odBoxOk 6
      ⟨2975, 2983, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_124 :
    m9t08_07bba_odBoxOk 6
      ⟨2983, 2991, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_125 :
    m9t08_07bba_odBoxOk 6
      ⟨2991, 2999, 256, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_126 :
    m9t08_07bba_odBoxOk 6
      ⟨2999, 3015, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_127 :
    m9t08_07bba_odBoxOk 6
      ⟨3015, 3031, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_128 :
    m9t08_07bba_odBoxOk 6
      ⟨3031, 3047, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_129 :
    m9t08_07bba_odBoxOk 6
      ⟨3047, 3063, 256, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_130 :
    m9t08_07bba_odBoxOk 6
      ⟨3063, 3079, 256, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_131 :
    m9t08_07bba_odBoxOk 6
      ⟨3079, 3095, 256, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_132 :
    m9t08_07bba_odBoxOk 6
      ⟨3095, 3111, 256, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_133 :
    m9t08_07bba_odBoxOk 6
      ⟨3111, 3127, 256, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_134 :
    m9t08_07bba_odBoxOk 6
      ⟨3127, 3143, 256, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_135 :
    m9t08_07bba_odBoxOk 6
      ⟨3143, 3159, 256, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_136 :
    m9t08_07bba_odBoxOk 6
      ⟨3159, 3191, 256, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_137 :
    m9t08_07bba_odBoxOk 6
      ⟨3191, 3223, 256, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_138 :
    m9t08_07bba_odBoxOk 6
      ⟨3223, 3255, 256, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_139 :
    m9t08_07bba_odBoxOk 6
      ⟨3255, 3287, 256, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_140 :
    m9t08_07bba_odBoxOk 6
      ⟨3287, 3319, 256, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_141 :
    m9t08_07bba_odBoxOk 6
      ⟨3319, 3351, 256, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_142 :
    m9t08_07bba_odBoxOk 6
      ⟨3351, 3383, 256, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_143 :
    m9t08_07bba_odBoxOk 6
      ⟨3383, 3415, 256, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_144 :
    m9t08_07bba_odBoxOk 6
      ⟨3415, 3447, 256, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_145 :
    m9t08_07bba_odBoxOk 6
      ⟨3447, 3479, 256, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_146 :
    m9t08_07bba_odBoxOk 6
      ⟨3479, 3511, 256, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_147 :
    m9t08_07bba_odBoxOk 6
      ⟨3511, 3543, 256, 47, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_148 :
    m9t08_07bba_odBoxOk 6
      ⟨3543, 3607, 256, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_149 :
    m9t08_07bba_odBoxOk 6
      ⟨3607, 3671, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_150 :
    m9t08_07bba_odBoxOk 6
      ⟨3671, 3735, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_151 :
    m9t08_07bba_odBoxOk 6
      ⟨3735, 3799, 256, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_152 :
    m9t08_07bba_odBoxOk 6
      ⟨3799, 3863, 256, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_153 :
    m9t08_07bba_odBoxOk 6
      ⟨3863, 3927, 256, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_154 :
    m9t08_07bba_odBoxOk 6
      ⟨3927, 3991, 256, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_155 :
    m9t08_07bba_odBoxOk 6
      ⟨3991, 4055, 256, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_156 :
    m9t08_07bba_odBoxOk 6
      ⟨4055, 4119, 256, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_157 :
    m9t08_07bba_odBoxOk 6
      ⟨4119, 4183, 256, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_158 :
    m9t08_07bba_odBoxOk 6
      ⟨4183, 4247, 256, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_159 :
    m9t08_07bba_odBoxOk 6
      ⟨4247, 4311, 256, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_160 :
    m9t08_07bba_odBoxOk 6
      ⟨4311, 4375, 256, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_161 :
    m9t08_07bba_odBoxOk 6
      ⟨4375, 4503, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_162 :
    m9t08_07bba_odBoxOk 6
      ⟨4503, 4631, 256, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_163 :
    m9t08_07bba_odBoxOk 6
      ⟨4631, 4759, 256, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_164 :
    m9t08_07bba_odBoxOk 6
      ⟨4759, 4887, 256, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_165 :
    m9t08_07bba_odBoxOk 6
      ⟨4887, 5015, 256, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_166 :
    m9t08_07bba_odBoxOk 6
      ⟨5015, 5143, 256, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_167 :
    m9t08_07bba_odBoxOk 6
      ⟨5143, 5271, 256, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_168 :
    m9t08_07bba_odBoxOk 6
      ⟨5271, 5399, 256, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_169 :
    m9t08_07bba_odBoxOk 6
      ⟨5399, 5527, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_170 :
    m9t08_07bba_odBoxOk 6
      ⟨5527, 5655, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_171 :
    m9t08_07bba_odBoxOk 6
      ⟨5655, 5783, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_172 :
    m9t08_07bba_odBoxOk 6
      ⟨5783, 5911, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_173 :
    m9t08_07bba_odBoxOk 6
      ⟨5911, 6039, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_174 :
    m9t08_07bba_odBoxOk 6
      ⟨6039, 6167, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_175 :
    m9t08_07bba_odBoxOk 6
      ⟨6167, 6295, 256, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_176 :
    m9t08_07bba_odBoxOk 6
      ⟨6295, 6551, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_177 :
    m9t08_07bba_odBoxOk 6
      ⟨6551, 6807, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_178 :
    m9t08_07bba_odBoxOk 6
      ⟨6807, 7063, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_179 :
    m9t08_07bba_odBoxOk 6
      ⟨7063, 7319, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_180 :
    m9t08_07bba_odBoxOk 6
      ⟨7319, 7575, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_181 :
    m9t08_07bba_odBoxOk 6
      ⟨7575, 7831, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_182 :
    m9t08_07bba_odBoxOk 6
      ⟨7831, 8087, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_183 :
    m9t08_07bba_odBoxOk 6
      ⟨8087, 8343, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_184 :
    m9t08_07bba_odBoxOk 6
      ⟨8343, 8599, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_185 :
    m9t08_07bba_odBoxOk 6
      ⟨8599, 8855, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_186 :
    m9t08_07bba_odBoxOk 6
      ⟨8855, 9111, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_187 :
    m9t08_07bba_odBoxOk 6
      ⟨9111, 9367, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_188 :
    m9t08_07bba_odBoxOk 6
      ⟨9367, 9623, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_189 :
    m9t08_07bba_odBoxOk 6
      ⟨9623, 9879, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_190 :
    m9t08_07bba_odBoxOk 6
      ⟨9879, 10135, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_191 :
    m9t08_07bba_odBoxOk 6
      ⟨10135, 10391, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_192 :
    m9t08_07bba_odBoxOk 6
      ⟨10391, 10647, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_193 :
    m9t08_07bba_odBoxOk 6
      ⟨10647, 10903, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_194 :
    m9t08_07bba_odBoxOk 6
      ⟨10903, 11415, 256, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_195 :
    m9t08_07bba_odBoxOk 6
      ⟨11415, 11927, 256, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_196 :
    m9t08_07bba_odBoxOk 6
      ⟨11927, 12439, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_197 :
    m9t08_07bba_odBoxOk 6
      ⟨12439, 12951, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_198 :
    m9t08_07bba_odBoxOk 6
      ⟨12951, 13463, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_199 :
    m9t08_07bba_odBoxOk 6
      ⟨13463, 13975, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_200 :
    m9t08_07bba_odBoxOk 6
      ⟨13975, 14487, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_201 :
    m9t08_07bba_odBoxOk 6
      ⟨28974, 29847, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_202 :
    m9t08_07bba_odBoxOk 6
      ⟨29847, 30720, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 6
      60 1
      2247 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 6
      60 1
      7 1 (m9t08_07bba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_59 <|
  hr
private theorem m9t08_07bba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 6
      60 1
      2951 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 6
      60 1
      2247 256 (m9t08_07bba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_119 <|
  hr
private theorem m9t08_07bba_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 6
      60 1
      7319 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 6
      60 1
      2951 256 (m9t08_07bba_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_179 <|
  hr
private theorem m9t08_07bba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 6
      60 1
      7319 256 m9t08_07bba_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od6_202 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_07bba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 6
      60 1
      7 1 m9t08_07bba_od6_boxes = true :=
  m9t08_07bba_od6_ok_s0 <|
  m9t08_07bba_od6_ok_s1 <|
  m9t08_07bba_od6_ok_s2 <|
  m9t08_07bba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
