/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07bbbCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.517]x[1.365469,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9aaa_07bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_07bbb_od6_0 :
    m9aaa_07bbb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_1 :
    m9aaa_07bbb_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_2 :
    m9aaa_07bbb_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_3 :
    m9aaa_07bbb_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_4 :
    m9aaa_07bbb_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_5 :
    m9aaa_07bbb_odBoxOk 6
      ⟨234, 235, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_6 :
    m9aaa_07bbb_odBoxOk 6
      ⟨235, 236, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_7 :
    m9aaa_07bbb_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_8 :
    m9aaa_07bbb_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_9 :
    m9aaa_07bbb_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_10 :
    m9aaa_07bbb_odBoxOk 6
      ⟨239, 240, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_11 :
    m9aaa_07bbb_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_12 :
    m9aaa_07bbb_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_13 :
    m9aaa_07bbb_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_14 :
    m9aaa_07bbb_odBoxOk 6
      ⟨483, 484, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_15 :
    m9aaa_07bbb_odBoxOk 6
      ⟨484, 485, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_16 :
    m9aaa_07bbb_odBoxOk 6
      ⟨970, 971, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_17 :
    m9aaa_07bbb_odBoxOk 6
      ⟨971, 972, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_18 :
    m9aaa_07bbb_odBoxOk 6
      ⟨972, 973, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_19 :
    m9aaa_07bbb_odBoxOk 6
      ⟨973, 974, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_20 :
    m9aaa_07bbb_odBoxOk 6
      ⟨974, 975, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_21 :
    m9aaa_07bbb_odBoxOk 6
      ⟨975, 976, 128, 41, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_22 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1952, 1953, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_23 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1953, 1954, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_24 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1954, 1955, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_25 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1955, 1957, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_26 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1957, 1959, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_27 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1959, 1961, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_28 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1961, 1963, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_29 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1963, 1965, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_30 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1965, 1969, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_31 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1969, 1973, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_32 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1973, 1977, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_33 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1977, 1981, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_34 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1981, 1985, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_35 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1985, 1989, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_36 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1989, 1997, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_37 :
    m9aaa_07bbb_odBoxOk 6
      ⟨1997, 2005, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_38 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2005, 2013, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_39 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2013, 2021, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_40 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2021, 2029, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_41 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2029, 2037, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_42 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2037, 2045, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_43 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2045, 2053, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_44 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2053, 2061, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_45 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2061, 2077, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_46 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2077, 2093, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_47 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2093, 2109, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_48 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2109, 2125, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_49 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2125, 2141, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_50 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2141, 2157, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_51 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2157, 2173, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_52 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2173, 2189, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_53 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2189, 2205, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_54 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2205, 2221, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_55 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2221, 2237, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_56 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2237, 2253, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_57 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2253, 2269, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_58 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2269, 2285, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_59 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2285, 2301, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_60 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2301, 2317, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_61 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2317, 2333, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_62 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2333, 2349, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_63 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2349, 2365, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_64 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2365, 2381, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_65 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2381, 2397, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_66 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2397, 2413, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_67 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2413, 2429, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_68 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2429, 2445, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_69 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2445, 2461, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_70 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2461, 2477, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_71 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2477, 2493, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_72 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2493, 2509, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_73 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2509, 2525, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_74 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2525, 2541, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_75 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2541, 2557, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_76 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2557, 2573, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_77 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2573, 2589, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_78 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2589, 2605, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_79 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2605, 2621, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_80 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2621, 2637, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_81 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2637, 2653, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_82 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2653, 2669, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_83 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2669, 2685, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_84 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2685, 2701, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_85 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2701, 2717, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_86 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2717, 2733, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_87 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2733, 2749, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_88 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2749, 2765, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_89 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2765, 2781, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_90 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2781, 2797, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_91 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2797, 2813, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_92 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2813, 2829, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_93 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2829, 2845, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_94 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2845, 2861, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_95 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2861, 2877, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_96 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2877, 2893, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_97 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2893, 2909, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_98 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2909, 2925, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_99 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2925, 2941, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_100 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2941, 2957, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_101 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2957, 2973, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_102 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2973, 2989, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_103 :
    m9aaa_07bbb_odBoxOk 6
      ⟨2989, 3005, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_104 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3005, 3021, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_105 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3021, 3037, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_106 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3037, 3053, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_107 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3053, 3069, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_108 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3069, 3085, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_109 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3085, 3101, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_110 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3101, 3117, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_111 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3117, 3133, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_112 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3133, 3149, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_113 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3149, 3165, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_114 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3165, 3181, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_115 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3181, 3197, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_116 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3197, 3213, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_117 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3213, 3229, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_118 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3229, 3261, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_119 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3261, 3293, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_120 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3293, 3325, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_121 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3325, 3357, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_122 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3357, 3389, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_123 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3389, 3421, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_124 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3421, 3453, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_125 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3453, 3485, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_126 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3485, 3517, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_127 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3517, 3549, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_128 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3549, 3581, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_129 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3581, 3613, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_130 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3613, 3645, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_131 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3645, 3677, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_132 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3677, 3709, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_133 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3709, 3741, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_134 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3741, 3805, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_135 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3805, 3869, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_136 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3869, 3933, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_137 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3933, 3997, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_138 :
    m9aaa_07bbb_odBoxOk 6
      ⟨3997, 4061, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_139 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4061, 4125, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_140 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4125, 4189, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_141 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4189, 4253, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_142 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4253, 4317, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_143 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4317, 4381, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_144 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4381, 4445, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_145 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4445, 4509, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_146 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4509, 4573, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_147 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4573, 4637, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_148 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4637, 4701, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_149 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4701, 4829, 256, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_150 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4829, 4957, 256, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_151 :
    m9aaa_07bbb_odBoxOk 6
      ⟨4957, 5085, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_152 :
    m9aaa_07bbb_odBoxOk 6
      ⟨5085, 5213, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_153 :
    m9aaa_07bbb_odBoxOk 6
      ⟨5213, 5341, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_154 :
    m9aaa_07bbb_odBoxOk 6
      ⟨5341, 5469, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_155 :
    m9aaa_07bbb_odBoxOk 6
      ⟨5469, 5597, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_156 :
    m9aaa_07bbb_odBoxOk 6
      ⟨5597, 5725, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_157 :
    m9aaa_07bbb_odBoxOk 6
      ⟨5725, 5853, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_158 :
    m9aaa_07bbb_odBoxOk 6
      ⟨5853, 5981, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_159 :
    m9aaa_07bbb_odBoxOk 6
      ⟨5981, 6109, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_160 :
    m9aaa_07bbb_odBoxOk 6
      ⟨6109, 6237, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_161 :
    m9aaa_07bbb_odBoxOk 6
      ⟨6237, 6365, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_162 :
    m9aaa_07bbb_odBoxOk 6
      ⟨6365, 6493, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_163 :
    m9aaa_07bbb_odBoxOk 6
      ⟨6493, 6621, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_164 :
    m9aaa_07bbb_odBoxOk 6
      ⟨6621, 6877, 256, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_165 :
    m9aaa_07bbb_odBoxOk 6
      ⟨6877, 7133, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_166 :
    m9aaa_07bbb_odBoxOk 6
      ⟨7133, 7389, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_167 :
    m9aaa_07bbb_odBoxOk 6
      ⟨7389, 7645, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_168 :
    m9aaa_07bbb_odBoxOk 6
      ⟨7645, 7901, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_169 :
    m9aaa_07bbb_odBoxOk 6
      ⟨7901, 8157, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_170 :
    m9aaa_07bbb_odBoxOk 6
      ⟨8157, 8413, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_171 :
    m9aaa_07bbb_odBoxOk 6
      ⟨8413, 8669, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_172 :
    m9aaa_07bbb_odBoxOk 6
      ⟨8669, 8925, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_173 :
    m9aaa_07bbb_odBoxOk 6
      ⟨8925, 9181, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_174 :
    m9aaa_07bbb_odBoxOk 6
      ⟨9181, 9437, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_175 :
    m9aaa_07bbb_odBoxOk 6
      ⟨9437, 9693, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_176 :
    m9aaa_07bbb_odBoxOk 6
      ⟨9693, 9949, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_177 :
    m9aaa_07bbb_odBoxOk 6
      ⟨9949, 10205, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_178 :
    m9aaa_07bbb_odBoxOk 6
      ⟨10205, 10461, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_179 :
    m9aaa_07bbb_odBoxOk 6
      ⟨10461, 10717, 256, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_180 :
    m9aaa_07bbb_odBoxOk 6
      ⟨10717, 11229, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_181 :
    m9aaa_07bbb_odBoxOk 6
      ⟨11229, 11741, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_182 :
    m9aaa_07bbb_odBoxOk 6
      ⟨11741, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 6
      48 1
      2301 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 6
      48 1
      7 1 (m9aaa_07bbb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_59 <|
  hr
private theorem m9aaa_07bbb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 6
      48 1
      3293 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 6
      48 1
      2301 256 (m9aaa_07bbb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_119 <|
  hr
private theorem m9aaa_07bbb_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 6
      48 1
      10717 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 6
      48 1
      3293 256 (m9aaa_07bbb_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_179 <|
  hr
private theorem m9aaa_07bbb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 6
      48 1
      10717 256 m9aaa_07bbb_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od6_182 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_07bbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 6
      48 1
      7 1 m9aaa_07bbb_od6_boxes = true :=
  m9aaa_07bbb_od6_ok_s0 <|
  m9aaa_07bbb_od6_ok_s1 <|
  m9aaa_07bbb_od6_ok_s2 <|
  m9aaa_07bbb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
