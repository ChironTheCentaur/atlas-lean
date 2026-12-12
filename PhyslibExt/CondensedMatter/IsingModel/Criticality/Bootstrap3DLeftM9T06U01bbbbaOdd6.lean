/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01bbbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.516875,0.517]x[1.39625,1.396375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t06u_01bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01bbbba_od6_0 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_1 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_2 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_3 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨58, 59, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_4 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_5 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_6 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_7 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_8 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨122, 123, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_9 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_10 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_11 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_12 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_13 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_14 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_15 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_16 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_17 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨505, 506, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_18 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨1012, 1013, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_19 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨1013, 1014, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_20 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2028, 2029, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_21 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2029, 2030, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_22 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2030, 2031, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_23 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2031, 2032, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_24 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2032, 2033, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_25 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2033, 2035, 256, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_26 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2035, 2037, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_27 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2037, 2039, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_28 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2039, 2043, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_29 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2043, 2047, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_30 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2047, 2051, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_31 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2051, 2059, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_32 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2059, 2067, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_33 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2067, 2075, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_34 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2075, 2083, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_35 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2083, 2091, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_36 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2091, 2107, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_37 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2107, 2123, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_38 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2123, 2139, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_39 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2139, 2155, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_40 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2155, 2171, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_41 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2171, 2187, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_42 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2187, 2203, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_43 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2203, 2235, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_44 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2235, 2267, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_45 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2267, 2299, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_46 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2299, 2331, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_47 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2331, 2363, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_48 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2363, 2395, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_49 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2395, 2427, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_50 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2427, 2459, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_51 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2459, 2491, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_52 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2491, 2523, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_53 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2523, 2555, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_54 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2555, 2587, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_55 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2587, 2619, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_56 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2619, 2651, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_57 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2651, 2683, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_58 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2683, 2715, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_59 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2715, 2747, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_60 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2747, 2779, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_61 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2779, 2811, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_62 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2811, 2843, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_63 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2843, 2875, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_64 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2875, 2907, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_65 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2907, 2923, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_66 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2923, 2939, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_67 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2939, 2955, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_68 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2955, 2971, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_69 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2971, 2987, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_70 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨2987, 3003, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_71 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3003, 3019, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_72 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3019, 3035, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_73 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3035, 3051, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_74 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3051, 3059, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_75 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3059, 3067, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_76 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3067, 3075, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_77 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3075, 3083, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_78 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3083, 3091, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_79 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3091, 3099, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_80 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3099, 3107, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_81 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3107, 3115, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_82 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3115, 3123, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_83 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3123, 3131, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_84 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3131, 3139, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_85 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3139, 3147, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_86 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3147, 3155, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_87 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3155, 3163, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_88 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3163, 3171, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_89 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3171, 3179, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_90 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3179, 3195, 256, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_91 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3195, 3211, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_92 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3211, 3227, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_93 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3227, 3243, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_94 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3243, 3259, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_95 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3259, 3275, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_96 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3275, 3291, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_97 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3291, 3307, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_98 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3307, 3339, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_99 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3339, 3371, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_100 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3371, 3403, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_101 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3403, 3435, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_102 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3435, 3467, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_103 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3467, 3499, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_104 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3499, 3531, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_105 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3531, 3563, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_106 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3563, 3595, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_107 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3595, 3659, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_108 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3659, 3723, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_109 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3723, 3787, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_110 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3787, 3851, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_111 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3851, 3915, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_112 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3915, 3979, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_113 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨3979, 4043, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_114 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨4043, 4107, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_115 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨4107, 4171, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_116 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨4171, 4235, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_117 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨4235, 4299, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_118 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨4299, 4427, 256, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_119 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨4427, 4555, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_120 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨4555, 4683, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_121 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨4683, 4811, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_122 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨4811, 4939, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_123 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨4939, 5067, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_124 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨5067, 5195, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_125 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨5195, 5323, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_126 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨5323, 5451, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_127 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨5451, 5579, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_128 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨5579, 5707, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_129 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨5707, 5835, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_130 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨5835, 5963, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_131 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨5963, 6091, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_132 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨6091, 6347, 256, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_133 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨6347, 6603, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_134 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨6603, 6859, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_135 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨6859, 7115, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_136 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨7115, 7371, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_137 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨7371, 7627, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_138 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨7627, 7883, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_139 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨7883, 8139, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_140 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨8139, 8395, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_141 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨8395, 8651, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_142 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨8651, 8907, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_143 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨8907, 9163, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_144 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨9163, 9419, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_145 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨9419, 9675, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_146 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨9675, 9931, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_147 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨9931, 10187, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_148 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨10187, 10699, 256, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_149 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨10699, 11211, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_150 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨11211, 11723, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_151 :
    m9t06u_01bbbba_odBoxOk 6
      ⟨11723, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 6
      48 1
      2747 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 6
      48 1
      7 1 (m9t06u_01bbbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_59 <|
  hr
private theorem m9t06u_01bbbba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 6
      48 1
      4555 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 6
      48 1
      2747 256 (m9t06u_01bbbba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_119 <|
  hr
private theorem m9t06u_01bbbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 6
      48 1
      4555 256 m9t06u_01bbbba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od6_151 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06u_01bbbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 6
      48 1
      7 1 m9t06u_01bbbba_od6_boxes = true :=
  m9t06u_01bbbba_od6_ok_s0 <|
  m9t06u_01bbbba_od6_ok_s1 <|
  m9t06u_01bbbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
