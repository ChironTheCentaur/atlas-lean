/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbCore

/-!
# Mixed Odd Chunk 3 for `[0.518312,0.5184]x[1.392125,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6as_00bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00bbabb_od3_0 :
    b6as_00bbabb_odBoxOk 3
      ⟨256, 257, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_1 :
    b6as_00bbabb_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_2 :
    b6as_00bbabb_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_3 :
    b6as_00bbabb_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_4 :
    b6as_00bbabb_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_5 :
    b6as_00bbabb_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_6 :
    b6as_00bbabb_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_7 :
    b6as_00bbabb_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_8 :
    b6as_00bbabb_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_9 :
    b6as_00bbabb_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_10 :
    b6as_00bbabb_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_11 :
    b6as_00bbabb_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_12 :
    b6as_00bbabb_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_13 :
    b6as_00bbabb_odBoxOk 3
      ⟨281, 283, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_14 :
    b6as_00bbabb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_15 :
    b6as_00bbabb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_16 :
    b6as_00bbabb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_17 :
    b6as_00bbabb_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_18 :
    b6as_00bbabb_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_19 :
    b6as_00bbabb_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_20 :
    b6as_00bbabb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_21 :
    b6as_00bbabb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_22 :
    b6as_00bbabb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_23 :
    b6as_00bbabb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_24 :
    b6as_00bbabb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_25 :
    b6as_00bbabb_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_26 :
    b6as_00bbabb_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_27 :
    b6as_00bbabb_odBoxOk 3
      ⟨584, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_28 :
    b6as_00bbabb_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_29 :
    b6as_00bbabb_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_30 :
    b6as_00bbabb_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_31 :
    b6as_00bbabb_odBoxOk 3
      ⟨1173, 1174, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_32 :
    b6as_00bbabb_odBoxOk 3
      ⟨1174, 1175, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_33 :
    b6as_00bbabb_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_34 :
    b6as_00bbabb_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_35 :
    b6as_00bbabb_odBoxOk 3
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_36 :
    b6as_00bbabb_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_37 :
    b6as_00bbabb_odBoxOk 3
      ⟨1179, 1180, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_38 :
    b6as_00bbabb_odBoxOk 3
      ⟨2360, 2361, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_39 :
    b6as_00bbabb_odBoxOk 3
      ⟨2361, 2362, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_40 :
    b6as_00bbabb_odBoxOk 3
      ⟨2362, 2363, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_41 :
    b6as_00bbabb_odBoxOk 3
      ⟨2363, 2364, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_42 :
    b6as_00bbabb_odBoxOk 3
      ⟨2364, 2365, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_43 :
    b6as_00bbabb_odBoxOk 3
      ⟨2365, 2366, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_44 :
    b6as_00bbabb_odBoxOk 3
      ⟨2366, 2367, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_45 :
    b6as_00bbabb_odBoxOk 3
      ⟨2367, 2368, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_46 :
    b6as_00bbabb_odBoxOk 3
      ⟨2368, 2369, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_47 :
    b6as_00bbabb_odBoxOk 3
      ⟨2369, 2370, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_48 :
    b6as_00bbabb_odBoxOk 3
      ⟨2370, 2371, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_49 :
    b6as_00bbabb_odBoxOk 3
      ⟨2371, 2372, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_50 :
    b6as_00bbabb_odBoxOk 3
      ⟨2372, 2373, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_51 :
    b6as_00bbabb_odBoxOk 3
      ⟨2373, 2375, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_52 :
    b6as_00bbabb_odBoxOk 3
      ⟨2375, 2377, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_53 :
    b6as_00bbabb_odBoxOk 3
      ⟨2377, 2379, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_54 :
    b6as_00bbabb_odBoxOk 3
      ⟨2379, 2381, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_55 :
    b6as_00bbabb_odBoxOk 3
      ⟨2381, 2383, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_56 :
    b6as_00bbabb_odBoxOk 3
      ⟨2383, 2385, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_57 :
    b6as_00bbabb_odBoxOk 3
      ⟨2385, 2387, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_58 :
    b6as_00bbabb_odBoxOk 3
      ⟨2387, 2389, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_59 :
    b6as_00bbabb_odBoxOk 3
      ⟨2389, 2391, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_60 :
    b6as_00bbabb_odBoxOk 3
      ⟨2391, 2395, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_61 :
    b6as_00bbabb_odBoxOk 3
      ⟨2395, 2399, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_62 :
    b6as_00bbabb_odBoxOk 3
      ⟨2399, 2403, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_63 :
    b6as_00bbabb_odBoxOk 3
      ⟨2403, 2407, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_64 :
    b6as_00bbabb_odBoxOk 3
      ⟨2407, 2411, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_65 :
    b6as_00bbabb_odBoxOk 3
      ⟨2411, 2415, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_66 :
    b6as_00bbabb_odBoxOk 3
      ⟨2415, 2419, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_67 :
    b6as_00bbabb_odBoxOk 3
      ⟨2419, 2423, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_68 :
    b6as_00bbabb_odBoxOk 3
      ⟨2423, 2427, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_69 :
    b6as_00bbabb_odBoxOk 3
      ⟨2427, 2431, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_70 :
    b6as_00bbabb_odBoxOk 3
      ⟨2431, 2435, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_71 :
    b6as_00bbabb_odBoxOk 3
      ⟨2435, 2443, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_72 :
    b6as_00bbabb_odBoxOk 3
      ⟨2443, 2451, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_73 :
    b6as_00bbabb_odBoxOk 3
      ⟨2451, 2459, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_74 :
    b6as_00bbabb_odBoxOk 3
      ⟨2459, 2467, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_75 :
    b6as_00bbabb_odBoxOk 3
      ⟨2467, 2475, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_76 :
    b6as_00bbabb_odBoxOk 3
      ⟨2475, 2483, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_77 :
    b6as_00bbabb_odBoxOk 3
      ⟨2483, 2491, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_78 :
    b6as_00bbabb_odBoxOk 3
      ⟨2491, 2499, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_79 :
    b6as_00bbabb_odBoxOk 3
      ⟨2499, 2507, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_80 :
    b6as_00bbabb_odBoxOk 3
      ⟨2507, 2515, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_81 :
    b6as_00bbabb_odBoxOk 3
      ⟨2515, 2523, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_82 :
    b6as_00bbabb_odBoxOk 3
      ⟨2523, 2531, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_83 :
    b6as_00bbabb_odBoxOk 3
      ⟨2531, 2539, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_84 :
    b6as_00bbabb_odBoxOk 3
      ⟨2539, 2547, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_85 :
    b6as_00bbabb_odBoxOk 3
      ⟨2547, 2555, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_86 :
    b6as_00bbabb_odBoxOk 3
      ⟨2555, 2563, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_87 :
    b6as_00bbabb_odBoxOk 3
      ⟨2563, 2571, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_88 :
    b6as_00bbabb_odBoxOk 3
      ⟨2571, 2579, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_89 :
    b6as_00bbabb_odBoxOk 3
      ⟨2579, 2587, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_90 :
    b6as_00bbabb_odBoxOk 3
      ⟨2587, 2595, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_91 :
    b6as_00bbabb_odBoxOk 3
      ⟨2595, 2611, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_92 :
    b6as_00bbabb_odBoxOk 3
      ⟨2611, 2627, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_93 :
    b6as_00bbabb_odBoxOk 3
      ⟨2627, 2643, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_94 :
    b6as_00bbabb_odBoxOk 3
      ⟨2643, 2659, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_95 :
    b6as_00bbabb_odBoxOk 3
      ⟨2659, 2675, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_96 :
    b6as_00bbabb_odBoxOk 3
      ⟨2675, 2691, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_97 :
    b6as_00bbabb_odBoxOk 3
      ⟨2691, 2707, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_98 :
    b6as_00bbabb_odBoxOk 3
      ⟨2707, 2723, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_99 :
    b6as_00bbabb_odBoxOk 3
      ⟨2723, 2739, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_100 :
    b6as_00bbabb_odBoxOk 3
      ⟨2739, 2755, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_101 :
    b6as_00bbabb_odBoxOk 3
      ⟨2755, 2771, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_102 :
    b6as_00bbabb_odBoxOk 3
      ⟨2771, 2787, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_103 :
    b6as_00bbabb_odBoxOk 3
      ⟨2787, 2795, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_104 :
    b6as_00bbabb_odBoxOk 3
      ⟨2795, 2803, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_105 :
    b6as_00bbabb_odBoxOk 3
      ⟨2803, 2811, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_106 :
    b6as_00bbabb_odBoxOk 3
      ⟨2811, 2819, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_107 :
    b6as_00bbabb_odBoxOk 3
      ⟨2819, 2827, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_108 :
    b6as_00bbabb_odBoxOk 3
      ⟨2827, 2835, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_109 :
    b6as_00bbabb_odBoxOk 3
      ⟨2835, 2843, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_110 :
    b6as_00bbabb_odBoxOk 3
      ⟨2843, 2851, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_111 :
    b6as_00bbabb_odBoxOk 3
      ⟨2851, 2859, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_112 :
    b6as_00bbabb_odBoxOk 3
      ⟨2859, 2867, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_113 :
    b6as_00bbabb_odBoxOk 3
      ⟨2867, 2875, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_114 :
    b6as_00bbabb_odBoxOk 3
      ⟨2875, 2883, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_115 :
    b6as_00bbabb_odBoxOk 3
      ⟨2883, 2891, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_116 :
    b6as_00bbabb_odBoxOk 3
      ⟨2891, 2899, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_117 :
    b6as_00bbabb_odBoxOk 3
      ⟨2899, 2907, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_118 :
    b6as_00bbabb_odBoxOk 3
      ⟨2907, 2915, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_119 :
    b6as_00bbabb_odBoxOk 3
      ⟨2915, 2923, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_120 :
    b6as_00bbabb_odBoxOk 3
      ⟨2923, 2931, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_121 :
    b6as_00bbabb_odBoxOk 3
      ⟨2931, 2939, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_122 :
    b6as_00bbabb_odBoxOk 3
      ⟨2939, 2947, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_123 :
    b6as_00bbabb_odBoxOk 3
      ⟨2947, 2955, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_124 :
    b6as_00bbabb_odBoxOk 3
      ⟨2955, 2963, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_125 :
    b6as_00bbabb_odBoxOk 3
      ⟨2963, 2971, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_126 :
    b6as_00bbabb_odBoxOk 3
      ⟨2971, 2979, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_127 :
    b6as_00bbabb_odBoxOk 3
      ⟨2979, 2987, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_128 :
    b6as_00bbabb_odBoxOk 3
      ⟨2987, 2995, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_129 :
    b6as_00bbabb_odBoxOk 3
      ⟨2995, 3003, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_130 :
    b6as_00bbabb_odBoxOk 3
      ⟨3003, 3011, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_131 :
    b6as_00bbabb_odBoxOk 3
      ⟨3011, 3019, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_132 :
    b6as_00bbabb_odBoxOk 3
      ⟨3019, 3027, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_133 :
    b6as_00bbabb_odBoxOk 3
      ⟨3027, 3035, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_134 :
    b6as_00bbabb_odBoxOk 3
      ⟨3035, 3043, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_135 :
    b6as_00bbabb_odBoxOk 3
      ⟨3043, 3051, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_136 :
    b6as_00bbabb_odBoxOk 3
      ⟨3051, 3059, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_137 :
    b6as_00bbabb_odBoxOk 3
      ⟨3059, 3067, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_138 :
    b6as_00bbabb_odBoxOk 3
      ⟨3067, 3075, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_139 :
    b6as_00bbabb_odBoxOk 3
      ⟨3075, 3083, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_140 :
    b6as_00bbabb_odBoxOk 3
      ⟨3083, 3091, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_141 :
    b6as_00bbabb_odBoxOk 3
      ⟨3091, 3107, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_142 :
    b6as_00bbabb_odBoxOk 3
      ⟨3107, 3123, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_143 :
    b6as_00bbabb_odBoxOk 3
      ⟨3123, 3139, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_144 :
    b6as_00bbabb_odBoxOk 3
      ⟨3139, 3155, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_145 :
    b6as_00bbabb_odBoxOk 3
      ⟨3155, 3171, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_146 :
    b6as_00bbabb_odBoxOk 3
      ⟨3171, 3187, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_147 :
    b6as_00bbabb_odBoxOk 3
      ⟨3187, 3203, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_148 :
    b6as_00bbabb_odBoxOk 3
      ⟨3203, 3219, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_149 :
    b6as_00bbabb_odBoxOk 3
      ⟨3219, 3235, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_150 :
    b6as_00bbabb_odBoxOk 3
      ⟨3235, 3251, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_151 :
    b6as_00bbabb_odBoxOk 3
      ⟨3251, 3267, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_152 :
    b6as_00bbabb_odBoxOk 3
      ⟨3267, 3283, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_153 :
    b6as_00bbabb_odBoxOk 3
      ⟨3283, 3299, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_154 :
    b6as_00bbabb_odBoxOk 3
      ⟨3299, 3331, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_155 :
    b6as_00bbabb_odBoxOk 3
      ⟨3331, 3363, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_156 :
    b6as_00bbabb_odBoxOk 3
      ⟨3363, 3395, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_157 :
    b6as_00bbabb_odBoxOk 3
      ⟨3395, 3427, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_158 :
    b6as_00bbabb_odBoxOk 3
      ⟨3427, 3459, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_159 :
    b6as_00bbabb_odBoxOk 3
      ⟨3459, 3491, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_160 :
    b6as_00bbabb_odBoxOk 3
      ⟨3491, 3523, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_161 :
    b6as_00bbabb_odBoxOk 3
      ⟨3523, 3555, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_162 :
    b6as_00bbabb_odBoxOk 3
      ⟨3555, 3587, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_163 :
    b6as_00bbabb_odBoxOk 3
      ⟨3587, 3619, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_164 :
    b6as_00bbabb_odBoxOk 3
      ⟨3619, 3651, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_165 :
    b6as_00bbabb_odBoxOk 3
      ⟨3651, 3683, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_166 :
    b6as_00bbabb_odBoxOk 3
      ⟨3683, 3715, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_167 :
    b6as_00bbabb_odBoxOk 3
      ⟨3715, 3747, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_168 :
    b6as_00bbabb_odBoxOk 3
      ⟨3747, 3811, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_169 :
    b6as_00bbabb_odBoxOk 3
      ⟨3811, 3875, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_170 :
    b6as_00bbabb_odBoxOk 3
      ⟨3875, 3939, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_171 :
    b6as_00bbabb_odBoxOk 3
      ⟨3939, 4003, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_172 :
    b6as_00bbabb_odBoxOk 3
      ⟨4003, 4067, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_173 :
    b6as_00bbabb_odBoxOk 3
      ⟨4067, 4131, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_174 :
    b6as_00bbabb_odBoxOk 3
      ⟨4131, 4195, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_175 :
    b6as_00bbabb_odBoxOk 3
      ⟨4195, 4259, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_176 :
    b6as_00bbabb_odBoxOk 3
      ⟨4259, 4323, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_177 :
    b6as_00bbabb_odBoxOk 3
      ⟨4323, 4387, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_178 :
    b6as_00bbabb_odBoxOk 3
      ⟨4387, 4451, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_179 :
    b6as_00bbabb_odBoxOk 3
      ⟨4451, 4515, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_180 :
    b6as_00bbabb_odBoxOk 3
      ⟨4515, 4579, 512, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_181 :
    b6as_00bbabb_odBoxOk 3
      ⟨4579, 4643, 512, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_182 :
    b6as_00bbabb_odBoxOk 3
      ⟨4643, 4707, 512, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_183 :
    b6as_00bbabb_odBoxOk 3
      ⟨4707, 4771, 512, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_184 :
    b6as_00bbabb_odBoxOk 3
      ⟨4771, 4835, 512, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_185 :
    b6as_00bbabb_odBoxOk 3
      ⟨4835, 4963, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_186 :
    b6as_00bbabb_odBoxOk 3
      ⟨4963, 5091, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_187 :
    b6as_00bbabb_odBoxOk 3
      ⟨5091, 5219, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_188 :
    b6as_00bbabb_odBoxOk 3
      ⟨5219, 5347, 512, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_189 :
    b6as_00bbabb_odBoxOk 3
      ⟨5347, 5475, 512, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_190 :
    b6as_00bbabb_odBoxOk 3
      ⟨5475, 5603, 512, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_191 :
    b6as_00bbabb_odBoxOk 3
      ⟨5603, 5731, 512, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_192 :
    b6as_00bbabb_odBoxOk 3
      ⟨5731, 5859, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_193 :
    b6as_00bbabb_odBoxOk 3
      ⟨5859, 5987, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_194 :
    b6as_00bbabb_odBoxOk 3
      ⟨5987, 6115, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_195 :
    b6as_00bbabb_odBoxOk 3
      ⟨6115, 6243, 512, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_196 :
    b6as_00bbabb_odBoxOk 3
      ⟨6243, 6371, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_197 :
    b6as_00bbabb_odBoxOk 3
      ⟨6371, 6499, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_198 :
    b6as_00bbabb_odBoxOk 3
      ⟨6499, 6627, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_199 :
    b6as_00bbabb_odBoxOk 3
      ⟨6627, 6755, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_200 :
    b6as_00bbabb_odBoxOk 3
      ⟨6755, 6883, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_201 :
    b6as_00bbabb_odBoxOk 3
      ⟨6883, 7011, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_202 :
    b6as_00bbabb_odBoxOk 3
      ⟨7011, 7267, 512, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_203 :
    b6as_00bbabb_odBoxOk 3
      ⟨7267, 7523, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_204 :
    b6as_00bbabb_odBoxOk 3
      ⟨7523, 7779, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_205 :
    b6as_00bbabb_odBoxOk 3
      ⟨7779, 8035, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_206 :
    b6as_00bbabb_odBoxOk 3
      ⟨8035, 8291, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_207 :
    b6as_00bbabb_odBoxOk 3
      ⟨8291, 8547, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_208 :
    b6as_00bbabb_odBoxOk 3
      ⟨8547, 8803, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_209 :
    b6as_00bbabb_odBoxOk 3
      ⟨8803, 9059, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_210 :
    b6as_00bbabb_odBoxOk 3
      ⟨9059, 9315, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_211 :
    b6as_00bbabb_odBoxOk 3
      ⟨9315, 9571, 512, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_212 :
    b6as_00bbabb_odBoxOk 3
      ⟨9571, 9827, 512, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_213 :
    b6as_00bbabb_odBoxOk 3
      ⟨9827, 10083, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_214 :
    b6as_00bbabb_odBoxOk 3
      ⟨10083, 10339, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_215 :
    b6as_00bbabb_odBoxOk 3
      ⟨10339, 10595, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_216 :
    b6as_00bbabb_odBoxOk 3
      ⟨10595, 10851, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_217 :
    b6as_00bbabb_odBoxOk 3
      ⟨10851, 11363, 512, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_218 :
    b6as_00bbabb_odBoxOk 3
      ⟨11363, 11875, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_219 :
    b6as_00bbabb_odBoxOk 3
      ⟨11875, 12387, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_220 :
    b6as_00bbabb_odBoxOk 3
      ⟨12387, 12899, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_221 :
    b6as_00bbabb_odBoxOk 3
      ⟨12899, 13411, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_222 :
    b6as_00bbabb_odBoxOk 3
      ⟨13411, 13923, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_223 :
    b6as_00bbabb_odBoxOk 3
      ⟨13923, 14435, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_224 :
    b6as_00bbabb_odBoxOk 3
      ⟨14435, 14947, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_225 :
    b6as_00bbabb_odBoxOk 3
      ⟨14947, 15459, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_226 :
    b6as_00bbabb_odBoxOk 3
      ⟨15459, 15971, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_227 :
    b6as_00bbabb_odBoxOk 3
      ⟨15971, 16483, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_228 :
    b6as_00bbabb_odBoxOk 3
      ⟨16483, 16995, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_229 :
    b6as_00bbabb_odBoxOk 3
      ⟨16995, 17507, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_230 :
    b6as_00bbabb_odBoxOk 3
      ⟨17507, 18019, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_231 :
    b6as_00bbabb_odBoxOk 3
      ⟨18019, 19043, 512, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_232 :
    b6as_00bbabb_odBoxOk 3
      ⟨19043, 20067, 512, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_233 :
    b6as_00bbabb_odBoxOk 3
      ⟨20067, 21091, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_234 :
    b6as_00bbabb_odBoxOk 3
      ⟨21091, 22115, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_235 :
    b6as_00bbabb_odBoxOk 3
      ⟨22115, 23139, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_236 :
    b6as_00bbabb_odBoxOk 3
      ⟨23139, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 3
      48 1
      2391 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 3
      48 1
      4 1 (b6as_00bbabb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_59 <|
  hr
private theorem b6as_00bbabb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 3
      48 1
      2923 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 3
      48 1
      2391 512 (b6as_00bbabb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_119 <|
  hr
private theorem b6as_00bbabb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 3
      48 1
      4515 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 3
      48 1
      2923 512 (b6as_00bbabb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_179 <|
  hr
private theorem b6as_00bbabb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 3
      48 1
      4515 512 b6as_00bbabb_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od3_236 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6as_00bbabb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 3
      48 1
      4 1 b6as_00bbabb_od3_boxes = true :=
  b6as_00bbabb_od3_ok_s0 <|
  b6as_00bbabb_od3_ok_s1 <|
  b6as_00bbabb_od3_ok_s2 <|
  b6as_00bbabb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
