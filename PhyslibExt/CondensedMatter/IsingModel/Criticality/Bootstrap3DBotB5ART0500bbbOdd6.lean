/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbbCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.383146,1.3835]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b5art5_00bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bbb_od6_0 :
    b5art5_00bbb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_1 :
    b5art5_00bbb_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_2 :
    b5art5_00bbb_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_3 :
    b5art5_00bbb_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_4 :
    b5art5_00bbb_odBoxOk 6
      ⟨116, 117, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_5 :
    b5art5_00bbb_odBoxOk 6
      ⟨234, 235, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_6 :
    b5art5_00bbb_odBoxOk 6
      ⟨235, 236, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_7 :
    b5art5_00bbb_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_8 :
    b5art5_00bbb_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_9 :
    b5art5_00bbb_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_10 :
    b5art5_00bbb_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_11 :
    b5art5_00bbb_odBoxOk 6
      ⟨480, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_12 :
    b5art5_00bbb_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_13 :
    b5art5_00bbb_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_14 :
    b5art5_00bbb_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_15 :
    b5art5_00bbb_odBoxOk 6
      ⟨484, 485, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_16 :
    b5art5_00bbb_odBoxOk 6
      ⟨485, 486, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_17 :
    b5art5_00bbb_odBoxOk 6
      ⟨972, 973, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_18 :
    b5art5_00bbb_odBoxOk 6
      ⟨973, 974, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_19 :
    b5art5_00bbb_odBoxOk 6
      ⟨974, 975, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_20 :
    b5art5_00bbb_odBoxOk 6
      ⟨975, 976, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_21 :
    b5art5_00bbb_odBoxOk 6
      ⟨976, 977, 128, 41, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_22 :
    b5art5_00bbb_odBoxOk 6
      ⟨1954, 1955, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_23 :
    b5art5_00bbb_odBoxOk 6
      ⟨1955, 1956, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_24 :
    b5art5_00bbb_odBoxOk 6
      ⟨1956, 1957, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_25 :
    b5art5_00bbb_odBoxOk 6
      ⟨1957, 1958, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_26 :
    b5art5_00bbb_odBoxOk 6
      ⟨1958, 1959, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_27 :
    b5art5_00bbb_odBoxOk 6
      ⟨1959, 1960, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_28 :
    b5art5_00bbb_odBoxOk 6
      ⟨1960, 1961, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_29 :
    b5art5_00bbb_odBoxOk 6
      ⟨1961, 1963, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_30 :
    b5art5_00bbb_odBoxOk 6
      ⟨1963, 1965, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_31 :
    b5art5_00bbb_odBoxOk 6
      ⟨1965, 1967, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_32 :
    b5art5_00bbb_odBoxOk 6
      ⟨1967, 1969, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_33 :
    b5art5_00bbb_odBoxOk 6
      ⟨1969, 1971, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_34 :
    b5art5_00bbb_odBoxOk 6
      ⟨1971, 1975, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_35 :
    b5art5_00bbb_odBoxOk 6
      ⟨1975, 1979, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_36 :
    b5art5_00bbb_odBoxOk 6
      ⟨1979, 1983, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_37 :
    b5art5_00bbb_odBoxOk 6
      ⟨1983, 1987, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_38 :
    b5art5_00bbb_odBoxOk 6
      ⟨1987, 1991, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_39 :
    b5art5_00bbb_odBoxOk 6
      ⟨1991, 1995, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_40 :
    b5art5_00bbb_odBoxOk 6
      ⟨1995, 2003, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_41 :
    b5art5_00bbb_odBoxOk 6
      ⟨2003, 2011, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_42 :
    b5art5_00bbb_odBoxOk 6
      ⟨2011, 2019, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_43 :
    b5art5_00bbb_odBoxOk 6
      ⟨2019, 2027, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_44 :
    b5art5_00bbb_odBoxOk 6
      ⟨2027, 2035, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_45 :
    b5art5_00bbb_odBoxOk 6
      ⟨2035, 2043, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_46 :
    b5art5_00bbb_odBoxOk 6
      ⟨2043, 2051, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_47 :
    b5art5_00bbb_odBoxOk 6
      ⟨2051, 2059, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_48 :
    b5art5_00bbb_odBoxOk 6
      ⟨2059, 2067, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_49 :
    b5art5_00bbb_odBoxOk 6
      ⟨2067, 2075, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_50 :
    b5art5_00bbb_odBoxOk 6
      ⟨2075, 2091, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_51 :
    b5art5_00bbb_odBoxOk 6
      ⟨2091, 2107, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_52 :
    b5art5_00bbb_odBoxOk 6
      ⟨2107, 2123, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_53 :
    b5art5_00bbb_odBoxOk 6
      ⟨2123, 2139, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_54 :
    b5art5_00bbb_odBoxOk 6
      ⟨2139, 2155, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_55 :
    b5art5_00bbb_odBoxOk 6
      ⟨2155, 2171, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_56 :
    b5art5_00bbb_odBoxOk 6
      ⟨2171, 2187, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_57 :
    b5art5_00bbb_odBoxOk 6
      ⟨2187, 2203, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_58 :
    b5art5_00bbb_odBoxOk 6
      ⟨2203, 2219, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_59 :
    b5art5_00bbb_odBoxOk 6
      ⟨2219, 2235, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_60 :
    b5art5_00bbb_odBoxOk 6
      ⟨2235, 2251, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_61 :
    b5art5_00bbb_odBoxOk 6
      ⟨2251, 2267, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_62 :
    b5art5_00bbb_odBoxOk 6
      ⟨2267, 2283, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_63 :
    b5art5_00bbb_odBoxOk 6
      ⟨2283, 2299, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_64 :
    b5art5_00bbb_odBoxOk 6
      ⟨2299, 2315, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_65 :
    b5art5_00bbb_odBoxOk 6
      ⟨2315, 2331, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_66 :
    b5art5_00bbb_odBoxOk 6
      ⟨2331, 2347, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_67 :
    b5art5_00bbb_odBoxOk 6
      ⟨2347, 2363, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_68 :
    b5art5_00bbb_odBoxOk 6
      ⟨2363, 2379, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_69 :
    b5art5_00bbb_odBoxOk 6
      ⟨2379, 2395, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_70 :
    b5art5_00bbb_odBoxOk 6
      ⟨2395, 2411, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_71 :
    b5art5_00bbb_odBoxOk 6
      ⟨2411, 2427, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_72 :
    b5art5_00bbb_odBoxOk 6
      ⟨2427, 2443, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_73 :
    b5art5_00bbb_odBoxOk 6
      ⟨2443, 2459, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_74 :
    b5art5_00bbb_odBoxOk 6
      ⟨2459, 2475, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_75 :
    b5art5_00bbb_odBoxOk 6
      ⟨2475, 2491, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_76 :
    b5art5_00bbb_odBoxOk 6
      ⟨2491, 2507, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_77 :
    b5art5_00bbb_odBoxOk 6
      ⟨2507, 2523, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_78 :
    b5art5_00bbb_odBoxOk 6
      ⟨2523, 2539, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_79 :
    b5art5_00bbb_odBoxOk 6
      ⟨2539, 2555, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_80 :
    b5art5_00bbb_odBoxOk 6
      ⟨2555, 2571, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_81 :
    b5art5_00bbb_odBoxOk 6
      ⟨2571, 2587, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_82 :
    b5art5_00bbb_odBoxOk 6
      ⟨2587, 2603, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_83 :
    b5art5_00bbb_odBoxOk 6
      ⟨2603, 2619, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_84 :
    b5art5_00bbb_odBoxOk 6
      ⟨2619, 2635, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_85 :
    b5art5_00bbb_odBoxOk 6
      ⟨2635, 2651, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_86 :
    b5art5_00bbb_odBoxOk 6
      ⟨2651, 2667, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_87 :
    b5art5_00bbb_odBoxOk 6
      ⟨2667, 2683, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_88 :
    b5art5_00bbb_odBoxOk 6
      ⟨2683, 2699, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_89 :
    b5art5_00bbb_odBoxOk 6
      ⟨2699, 2715, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_90 :
    b5art5_00bbb_odBoxOk 6
      ⟨2715, 2731, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_91 :
    b5art5_00bbb_odBoxOk 6
      ⟨2731, 2747, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_92 :
    b5art5_00bbb_odBoxOk 6
      ⟨2747, 2763, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_93 :
    b5art5_00bbb_odBoxOk 6
      ⟨2763, 2779, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_94 :
    b5art5_00bbb_odBoxOk 6
      ⟨2779, 2795, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_95 :
    b5art5_00bbb_odBoxOk 6
      ⟨2795, 2811, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_96 :
    b5art5_00bbb_odBoxOk 6
      ⟨2811, 2827, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_97 :
    b5art5_00bbb_odBoxOk 6
      ⟨2827, 2843, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_98 :
    b5art5_00bbb_odBoxOk 6
      ⟨2843, 2859, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_99 :
    b5art5_00bbb_odBoxOk 6
      ⟨2859, 2875, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_100 :
    b5art5_00bbb_odBoxOk 6
      ⟨2875, 2891, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_101 :
    b5art5_00bbb_odBoxOk 6
      ⟨2891, 2907, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_102 :
    b5art5_00bbb_odBoxOk 6
      ⟨2907, 2923, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_103 :
    b5art5_00bbb_odBoxOk 6
      ⟨2923, 2939, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_104 :
    b5art5_00bbb_odBoxOk 6
      ⟨2939, 2955, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_105 :
    b5art5_00bbb_odBoxOk 6
      ⟨2955, 2971, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_106 :
    b5art5_00bbb_odBoxOk 6
      ⟨2971, 2987, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_107 :
    b5art5_00bbb_odBoxOk 6
      ⟨2987, 3003, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_108 :
    b5art5_00bbb_odBoxOk 6
      ⟨3003, 3019, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_109 :
    b5art5_00bbb_odBoxOk 6
      ⟨3019, 3035, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_110 :
    b5art5_00bbb_odBoxOk 6
      ⟨3035, 3051, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_111 :
    b5art5_00bbb_odBoxOk 6
      ⟨3051, 3067, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_112 :
    b5art5_00bbb_odBoxOk 6
      ⟨3067, 3083, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_113 :
    b5art5_00bbb_odBoxOk 6
      ⟨3083, 3099, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_114 :
    b5art5_00bbb_odBoxOk 6
      ⟨3099, 3115, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_115 :
    b5art5_00bbb_odBoxOk 6
      ⟨3115, 3131, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_116 :
    b5art5_00bbb_odBoxOk 6
      ⟨3131, 3147, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_117 :
    b5art5_00bbb_odBoxOk 6
      ⟨3147, 3163, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_118 :
    b5art5_00bbb_odBoxOk 6
      ⟨3163, 3179, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_119 :
    b5art5_00bbb_odBoxOk 6
      ⟨3179, 3195, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_120 :
    b5art5_00bbb_odBoxOk 6
      ⟨3195, 3211, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_121 :
    b5art5_00bbb_odBoxOk 6
      ⟨3211, 3227, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_122 :
    b5art5_00bbb_odBoxOk 6
      ⟨3227, 3243, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_123 :
    b5art5_00bbb_odBoxOk 6
      ⟨3243, 3259, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_124 :
    b5art5_00bbb_odBoxOk 6
      ⟨3259, 3291, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_125 :
    b5art5_00bbb_odBoxOk 6
      ⟨3291, 3323, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_126 :
    b5art5_00bbb_odBoxOk 6
      ⟨3323, 3355, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_127 :
    b5art5_00bbb_odBoxOk 6
      ⟨3355, 3387, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_128 :
    b5art5_00bbb_odBoxOk 6
      ⟨3387, 3419, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_129 :
    b5art5_00bbb_odBoxOk 6
      ⟨3419, 3451, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_130 :
    b5art5_00bbb_odBoxOk 6
      ⟨3451, 3483, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_131 :
    b5art5_00bbb_odBoxOk 6
      ⟨3483, 3515, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_132 :
    b5art5_00bbb_odBoxOk 6
      ⟨3515, 3547, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_133 :
    b5art5_00bbb_odBoxOk 6
      ⟨3547, 3579, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_134 :
    b5art5_00bbb_odBoxOk 6
      ⟨3579, 3611, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_135 :
    b5art5_00bbb_odBoxOk 6
      ⟨3611, 3643, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_136 :
    b5art5_00bbb_odBoxOk 6
      ⟨3643, 3675, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_137 :
    b5art5_00bbb_odBoxOk 6
      ⟨3675, 3707, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_138 :
    b5art5_00bbb_odBoxOk 6
      ⟨3707, 3739, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_139 :
    b5art5_00bbb_odBoxOk 6
      ⟨3739, 3771, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_140 :
    b5art5_00bbb_odBoxOk 6
      ⟨3771, 3835, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_141 :
    b5art5_00bbb_odBoxOk 6
      ⟨3835, 3899, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_142 :
    b5art5_00bbb_odBoxOk 6
      ⟨3899, 3963, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_143 :
    b5art5_00bbb_odBoxOk 6
      ⟨3963, 4027, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_144 :
    b5art5_00bbb_odBoxOk 6
      ⟨4027, 4091, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_145 :
    b5art5_00bbb_odBoxOk 6
      ⟨4091, 4155, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_146 :
    b5art5_00bbb_odBoxOk 6
      ⟨4155, 4219, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_147 :
    b5art5_00bbb_odBoxOk 6
      ⟨4219, 4283, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_148 :
    b5art5_00bbb_odBoxOk 6
      ⟨4283, 4347, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_149 :
    b5art5_00bbb_odBoxOk 6
      ⟨4347, 4411, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_150 :
    b5art5_00bbb_odBoxOk 6
      ⟨4411, 4475, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_151 :
    b5art5_00bbb_odBoxOk 6
      ⟨4475, 4539, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_152 :
    b5art5_00bbb_odBoxOk 6
      ⟨4539, 4603, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_153 :
    b5art5_00bbb_odBoxOk 6
      ⟨4603, 4667, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_154 :
    b5art5_00bbb_odBoxOk 6
      ⟨4667, 4731, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_155 :
    b5art5_00bbb_odBoxOk 6
      ⟨4731, 4795, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_156 :
    b5art5_00bbb_odBoxOk 6
      ⟨4795, 4923, 256, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_157 :
    b5art5_00bbb_odBoxOk 6
      ⟨4923, 5051, 256, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_158 :
    b5art5_00bbb_odBoxOk 6
      ⟨5051, 5179, 256, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_159 :
    b5art5_00bbb_odBoxOk 6
      ⟨5179, 5307, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_160 :
    b5art5_00bbb_odBoxOk 6
      ⟨5307, 5435, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_161 :
    b5art5_00bbb_odBoxOk 6
      ⟨5435, 5563, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_162 :
    b5art5_00bbb_odBoxOk 6
      ⟨5563, 5691, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_163 :
    b5art5_00bbb_odBoxOk 6
      ⟨5691, 5819, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_164 :
    b5art5_00bbb_odBoxOk 6
      ⟨5819, 5947, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_165 :
    b5art5_00bbb_odBoxOk 6
      ⟨5947, 6075, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_166 :
    b5art5_00bbb_odBoxOk 6
      ⟨6075, 6203, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_167 :
    b5art5_00bbb_odBoxOk 6
      ⟨6203, 6331, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_168 :
    b5art5_00bbb_odBoxOk 6
      ⟨6331, 6459, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_169 :
    b5art5_00bbb_odBoxOk 6
      ⟨6459, 6587, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_170 :
    b5art5_00bbb_odBoxOk 6
      ⟨6587, 6715, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_171 :
    b5art5_00bbb_odBoxOk 6
      ⟨6715, 6843, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_172 :
    b5art5_00bbb_odBoxOk 6
      ⟨6843, 7099, 256, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_173 :
    b5art5_00bbb_odBoxOk 6
      ⟨7099, 7355, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_174 :
    b5art5_00bbb_odBoxOk 6
      ⟨7355, 7611, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_175 :
    b5art5_00bbb_odBoxOk 6
      ⟨7611, 7867, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_176 :
    b5art5_00bbb_odBoxOk 6
      ⟨7867, 8123, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_177 :
    b5art5_00bbb_odBoxOk 6
      ⟨8123, 8379, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_178 :
    b5art5_00bbb_odBoxOk 6
      ⟨8379, 8635, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_179 :
    b5art5_00bbb_odBoxOk 6
      ⟨8635, 8891, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_180 :
    b5art5_00bbb_odBoxOk 6
      ⟨8891, 9147, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_181 :
    b5art5_00bbb_odBoxOk 6
      ⟨9147, 9403, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_182 :
    b5art5_00bbb_odBoxOk 6
      ⟨9403, 9659, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_183 :
    b5art5_00bbb_odBoxOk 6
      ⟨9659, 9915, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_184 :
    b5art5_00bbb_odBoxOk 6
      ⟨9915, 10171, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_185 :
    b5art5_00bbb_odBoxOk 6
      ⟨10171, 10427, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_186 :
    b5art5_00bbb_odBoxOk 6
      ⟨10427, 10683, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_187 :
    b5art5_00bbb_odBoxOk 6
      ⟨10683, 10939, 256, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_188 :
    b5art5_00bbb_odBoxOk 6
      ⟨10939, 11451, 256, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_189 :
    b5art5_00bbb_odBoxOk 6
      ⟨22902, 23739, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_190 :
    b5art5_00bbb_odBoxOk 6
      ⟨23739, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 6
      48 1
      2235 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 6
      48 1
      7 1 (b5art5_00bbb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_59 <|
  hr
private theorem b5art5_00bbb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 6
      48 1
      3195 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 6
      48 1
      2235 256 (b5art5_00bbb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_119 <|
  hr
private theorem b5art5_00bbb_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 6
      48 1
      8891 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 6
      48 1
      3195 256 (b5art5_00bbb_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_179 <|
  hr
private theorem b5art5_00bbb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 6
      48 1
      8891 256 b5art5_00bbb_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od6_190 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5art5_00bbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 6
      48 1
      7 1 b5art5_00bbb_od6_boxes = true :=
  b5art5_00bbb_od6_ok_s0 <|
  b5art5_00bbb_od6_ok_s1 <|
  b5art5_00bbb_od6_ok_s2 <|
  b5art5_00bbb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
